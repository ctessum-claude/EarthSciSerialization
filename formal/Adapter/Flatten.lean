import Adapter.CouplingImports
import Adapter.Rewrite
import Esm.Flattening.System

/-! `esm-lean flatten`: read a document, resolve its mounts and coupling imports, and
print what `Esm.Flattening.flatten` makes of it. -/

namespace Adapter.Flatten

open Esm.Document (Json)
open Esm.Rewrite.Imports (Failure get string?)
open Esm.Flattening (invalid readEntries)

/-- Load a document for flattening: a coupling library on its own is checked
(§10.9) and has nothing to flatten; a document's `coupling_import` entries are
expanded after its mounts resolve (§10.10.3). -/
private def load (file : System.FilePath) : IO (Except Failure (Json × Json)) := do
  let authored ← match ← Rewrite.loadSource file with
    | .error error => return .error error
    | .ok authored => pure authored
  if (get authored "coupling_roles").isSome then
    -- §4.9.1.3 walks a role key before the library's payload is judged.
    return readEntries authored "coupling_roles" >>= SubsystemMounts.checkWalkedKeys "" "coupling_roles" >>=
      fun () => CouplingImports.checkLibrary file.toString authored >>= fun () =>
      .error (invalid "flatten requires a model or reaction system")
  let hasImports := (get authored "coupling").any fun
    | .arr entries => entries.any fun entry => (get entry "type" >>= string?) == some "coupling_import"
    | _ => false
  let resolved ← match ← Rewrite.resolveSource file authored (keepMountedDefinitions := hasImports) with
    | .error error => return .error error
    | .ok resolved => match Rewrite.loadRewrites resolved with
      | .error error => return .error error
      | .ok migrated => pure migrated
  pure ((← CouplingImports.expand file resolved authored) >>= fun (document, authored, deferred) => do
    return (← Rewrite.appliedProjection document authored deferred, authored))

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: esm-lean flatten <document.esm>"; return 2
  let result : Except Failure (Json × List Json) ← try
      pure ((← load (System.FilePath.mk file)) >>= fun (document, authored) =>
        Esm.Flattening.flatten document authored)
    catch error => pure (.error (invalid error.toString))
  match result with
  | .ok (output, warnings) =>
    for warning in warnings do IO.eprintln (Doc.render (.obj [("warning", warning)]))
    IO.println (Doc.render output); return 0
  | .error error =>
    IO.eprintln (Doc.render (.obj [("code", .str error.code), ("detail", .str error.detail)]))
    return 1

end Adapter.Flatten
