import Adapter.CouplingImports
import Adapter.Rewrite
import Adapter.Static
import Esm.Validity.Build
import Esm.Validity.Check

/-! `esm-lean validate <document.esm>…`: every error of each document.

Writes one JSON object for each document, on one line:

    {"path": …, "valid": …, "loads": …, "errors": [{"code", "path", "details", "names"}], "warnings": […]}

`path` of an error is a JSON Pointer. A document that does not load has the one error of
its loader, and `"loads": false`. The rules are `Esm.Validity`; this file reads the
document and prints the findings. -/

namespace Adapter.Validate

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get string?)
open Esm.Validity (Finding Views)

/-- What a check of one document gives. -/
structure Report where
  loads : Bool
  errors : List Finding
  warnings : List Finding := []

/-- The index sets whose size a data source's `extent` gives (§8.9.4), from the document as
written. -/
private def sourcedSets (authored : Json) : List String :=
  let sampled := (entries authored "data_sources").filterMap fun (_, source) =>
    get source "extent" >>= (get · "metaparameter") >>= string?
  (entries authored "index_sets").filterMap fun (name, set) => do
    let size ← get set "size" >>= string?
    guard (sampled.contains size)
    return name

/-- A failure of the loader, at the place that is known: that of the mount it is in. -/
private def refused (failure : Failure) (path : List String := []) : Report :=
  ⟨false, [⟨failure.code, path, [("detail", .str failure.detail)], []⟩], []⟩

/-- A document in the form of §11.4.4, where the old `initialization_equations` are `ic`
equations. The refusal says its code, place and reason. -/
private def migrated (document : Json) : Except Finding Json :=
  (Esm.Document.Source.InitMigration.migrate document).mapError fun message =>
    match message.splitOn ": " with
    | code :: place :: reason =>
      ⟨code, (place.splitOn "/").tail, [("detail", .str (": ".intercalate reason))], []⟩
    | _ => ⟨"invalid_document", [], [("detail", .str message)], []⟩

/-- The checks of a loader that need only the document itself (§2.2.4, §4.9.1). Each
stops the load. -/
private def sourceFindings (raw : Json) : List Finding :=
  match Esm.Validity.fileFault true raw, Esm.Validity.solverFindings raw with
  | some fault, _ => [fault]
  | none, finding :: _ => [finding]
  | none, [] => Esm.Validity.nameFindings raw

/-- The first error of a document's recurrences (§4.3.1.1), which the evaluator reads. -/
private def recurrenceFindings (views : Views) : List Finding :=
  if !Esm.Validity.hasRecurrence views then []
  else match Static.recurrenceFault (Doc.render views.expanded) with
    | some (code, path) => [⟨code, (path.splitOn "/").tail, [], []⟩]
    | none => []

private def load (file : System.FilePath) : IO (Except Failure Report) := do
  let text ← IO.FS.readFile file
  let raw ← match OrderedJson.parse text with
    | .error error => return .error ⟨"invalid_document", error⟩
    | .ok raw => pure raw
  let early := sourceFindings raw
  unless early.isEmpty do return .ok ⟨false, early, []⟩
  let authored ← match ← Rewrite.loadSource file with
    | .error failure => return .error failure
    | .ok authored => pure authored
  if (get authored "coupling_roles").isSome then
    return (CouplingImports.checkLibrary file.toString authored).map fun () => ⟨true, [], []⟩
  let edge ← IO.mkRef []
  let resolved ← match ← Rewrite.resolveSource file authored (edge := some edge) with
    | .ok resolved => pure resolved
    | .error failure =>
      let mounting ← edge.get
      let place := (Esm.Validity.components authored).find? (·.path == mounting)
      return .ok (refused failure ((place.map (·.location)).getD []))
  if SubsystemMounts.isLifted resolved then
    return .ok (refused ⟨"unsupported_construct", "validating a component that lift_over mounts"⟩)
  return do
    let expanded ← Rewrite.expandedProjection resolved authored
    match migrated resolved, migrated expanded with
    | .ok resolved, .ok expanded =>
      let views : Views := ⟨resolved, expanded, sourcedSets authored⟩
      return ⟨true, Esm.Validity.validate views ++ recurrenceFindings views, Esm.Validity.warnings views⟩
    | .error finding, _ | _, .error finding => return ⟨false, [finding], []⟩

/-- The first error with which a build refuses a document that loads
(`Esm.Validity.buildFindings`), for the evaluator. A document that this loader cannot read
is left to the evaluator's own reading. -/
def buildFault (file : System.FilePath) : IO (Option Finding) := do
  let .ok authored ← Rewrite.loadSource file | return none
  let .ok resolved ← Rewrite.resolveSource file authored | return none
  if SubsystemMounts.isLifted resolved then return none
  let .ok applied := Rewrite.appliedProjection resolved authored | return none
  return (Esm.Validity.buildFindings Esm.Rewrite.valueArguments applied).head?

/-- Every error of a document. -/
def check (file : System.FilePath) : IO Report := do
  try
    match ← load file with
    | .ok report => return report
    | .error failure => return refused failure
  catch error => return refused ⟨"invalid_document", error.toString⟩

private def findingJson (finding : Finding) : Json :=
  .obj [("code", .str finding.code), ("path", .str (Esm.Validity.pointer finding.path)),
    ("details", .obj finding.details), ("names", .arr (finding.names.map .str))]

private def reportJson (path : String) (report : Report) : Json :=
  .obj [("path", .str path), ("valid", .bool report.errors.isEmpty), ("loads", .bool report.loads),
    ("errors", .arr (report.errors.map findingJson)),
    ("warnings", .arr (report.warnings.map findingJson))]

/-- Check the documents that are named, or, with `-`, those that standard input lists one
on each line. Exit status 1 when a document has an error. -/
def main (args : List String) : IO UInt32 := do
  let paths ← match args with
    | [] => IO.eprintln "usage: esm-lean validate <document.esm>… | -"; return 2
    | ["-"] => return ← check' (((← (← IO.getStdin).readToEnd).splitOn "\n").filter (!·.isEmpty))
    | paths => pure paths
  check' paths
where
  check' (paths : List String) : IO UInt32 := do
    -- Each document is its own task: they share nothing.
    let tasks ← paths.mapM fun (path : String) => return (path, ← IO.asTask (check path))
    let mut clean := true
    for (path, task) in (tasks : List (String × Task (Except IO.Error Report))) do
      let report ← IO.ofExcept task.get
      clean := clean && report.errors.isEmpty
      IO.println (Doc.render (reportJson path report))
    return if clean then 0 else 1

end Adapter.Validate
