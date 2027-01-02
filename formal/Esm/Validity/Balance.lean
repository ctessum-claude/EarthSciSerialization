import Esm.Validity.Cycles

/-! # As many equations as unknowns (esm-spec §4.9.4, item 1) -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries get string? strings)
open Esm.Scoping (mentionsOp)

/-- The top-level components that a coupling entry names in `systems`, `from` or `to`, by
their first segment. Their equations balance only once they are composed. -/
def coupledComponents (document : Json) : List String :=
  (items document "coupling").flatMap fun (entry, _) =>
    let systems := ((get entry "systems").map strings).getD []
    let ends := ["from", "to"].filterMap fun key => get entry key >>= string?
    (systems ++ ends).map fun name => (Esm.Scoping.segments name).headD name

/-- The number of equations, given the variable each one writes. All the equations that
write one array count as one. -/
def equationCount (isArray : String → Bool) (targets : List (Option String)) : Nat :=
  let (arrays, whole) := targets.partition (·.any isArray)
  whole.length + (Std.HashSet.ofList (arrays.filterMap id)).size

/-- The unknowns and the equations of one top-level model and its model subsystems. -/
structure Count where
  /-- The unknowns, as paths from the model (`x`, `Sub.x`), with their qualified names. -/
  unknowns : List (String × String)
  /-- The number of equations. All equations that write one array count as one. -/
  equations : Nat
  /-- The unknowns no equation writes. -/
  missing : List String

/-- Count a model. `parts` are its model components and `writers` the equations they
hold. -/
def count (scope : Scope) (model : Component) (parts : List Component) (writers : List Writer) : Count :=
  let declared := (parts.flatMap Component.declares).filter (!·.isParameter)
  let unknowns := declared.map fun entry =>
    (Esm.Scoping.dotted (entry.owner.path.drop model.path.length ++ [entry.name]), entry.qualified)
  let own := Std.HashSet.ofList (unknowns.map Prod.snd)
  let written := Std.HashSet.ofList (writers.filterMap (·.target))
  let arrays := Std.HashSet.ofList (writers.filterMap fun writer => do
    let name ← writer.target
    guard (own.contains name)
    let entry ← scope.declared[name]?
    guard (!entry.shape.isEmpty || Esm.Scoping.writesElements writer.equation.lhs)
    return name)
  { unknowns, equations := equationCount arrays.contains (writers.map (·.target))
    missing := (unknowns.filter fun (_, name) => !written.contains name).map Prod.fst }

/-- **A model has as many equations as unknowns** (`equation_count_mismatch`, at the
model). Not checked for a model that a coupling entry names, nor for an operator model,
whose equations read `_var`. -/
def balanceFindings (scope : Scope) (writers : List Writer) : List Finding :=
  let coupled := coupledComponents scope.document
  let byRoot := Std.HashMap.ofList ((topLevel scope.document).map fun top => (top.name, top.withSubsystems))
  (topLevel scope.document).filterMap fun model => do
    guard (!model.reaction && !coupled.contains model.name)
    let parts := ((byRoot[model.name]?).getD []).filter (!·.reaction)
    guard (!parts.any Component.isOperator)
    let held := writers.filter fun writer =>
      !writer.equation.component.reaction && writer.equation.component.path.head? == model.path.head?
    let count := count scope model parts held
    guard (count.unknowns.length != count.equations)
    let names (values : List String) := Json.arr ((sortedNames values).map .str)
    let missing : Entries := if count.missing.isEmpty then []
      else [("missing_equations_for", names count.missing)]
    return ⟨"equation_count_mismatch", model.location,
      [("unknowns", names (count.unknowns.map Prod.fst)),
        ("equations", .num (.int count.equations))] ++ missing, []⟩

end Esm.Validity
