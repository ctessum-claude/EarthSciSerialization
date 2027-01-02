import Adapter.Rewrite
import Esm.Document.Save

/-! `esm-lean save`: the document a binding writes after it has loaded one (esm-spec
§9.6.4 rule 5, §4.7). Mounts are resolved in place, and every operator call and the
definitions it needs are kept. -/

namespace Adapter.Save

open Esm.Document (Json)
open Esm.Rewrite.Imports (Failure get)

/-- A library of operators on its own has no importer to close it, so its metaparameters
stay open. One that imports nothing is saved as it is, and another with the definitions
it imports in place of the imports (§9.6.4 rule 5, "Generic load"). -/
private def isLibrary (document : Json) : Bool :=
  ["operators", "metaparameters"].any (fun key => (get document key).isSome) &&
    ["models", "reaction_systems"].all fun key => (get document key).isNone

private def save (file : System.FilePath) : IO (Except Failure Json) := do
  let authored ← match ← Rewrite.loadSource file with
    | .error error => return .error error
    | .ok authored => pure authored
  if isLibrary authored then
    let library ← if (get authored "operator_imports").isSome then OperatorImports.resolve file authored
      else pure (.ok authored)
    return library.map (Rewrite.sortEmitted ∘ Esm.Document.Save.raiseVersion)
  let resolved ← Rewrite.resolveSource file authored
  pure do
    let resolved ← resolved
    let components := ["models", "reaction_systems"].flatMap (Esm.Rewrite.Imports.entries resolved)
    if components.any fun (_, component) => Esm.Document.Version.hasField "lift_over" component then
      throw ⟨"unsupported_construct", "saving a component that lift_over mounts"⟩
    Rewrite.emittedProjection (← Rewrite.loadRewrites resolved) authored

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: esm-lean save <document.esm>"; return 2
  let result ← try save (System.FilePath.mk file)
    catch error => pure (.error ⟨"invalid_document", error.toString⟩)
  match result with
  | .ok output => IO.println (Doc.render output); return 0
  | .error error =>
    IO.eprintln (Doc.render (.obj [("code", .str error.code), ("detail", .str error.detail)]))
    return 1

end Adapter.Save
