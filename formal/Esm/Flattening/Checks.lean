import Esm.Flattening.Coupled
import Esm.Flattening.Cells
import Esm.Validity.Balance
import Esm.Validity.Declarations
import Esm.Validity.Faq
import Esm.Validity.Names

/-! Checks of a flattened system: conflicting derivatives, cycles of observed unknowns and the cells each equation writes. -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)
open Esm.Validity (cyclesOf dropRecurrences sortedNames)

/-- Refuse a document that breaks a rule of `Esm.Validity`, by its first finding. -/
def refuse (findings : List Esm.Validity.Finding) : Except Failure Unit :=
  match findings with
  | [] => .ok ()
  | finding :: _ =>
    let about := finding.names ++ finding.details.filterMap (string? ·.2)
    .error ⟨finding.code, ", ".intercalate (Esm.Validity.pointer finding.path :: about.eraseDups)⟩

/-- The rules on one component that must hold before its names are read in full: reserved
names, event affects, initial conditions in a reaction system, equations that define a
parameter, unbound subscripts, the axes of `_var` and the sources of data. -/
def componentFindings (scope : Esm.Validity.Scope) : List Esm.Validity.Finding :=
  let equations := scope.components.flatMap Esm.Validity.Component.equations
  Esm.Validity.reservedFindings scope ++ scope.components.flatMap (Esm.Validity.affectFindings scope) ++
    scope.components.flatMap Esm.Validity.reactionInitialFindings ++
    equations.flatMap (Esm.Validity.parameterFindings scope) ++
    equations.flatMap (Esm.Validity.subscriptFindings scope) ++
    scope.components.flatMap (Esm.Validity.placeholderFindings scope) ++
    (scope.components.flatMap Esm.Validity.Component.declares).flatMap
      (Esm.Validity.dataSourceFindings scope.document)

/-- The definitions of the observed unknowns make no cycle (`Esm.Validity.cyclesOf`). -/
def checkObservedCycles (arrayed : String → Bool) (observed : List Variable)
    (equations : List Equation) : Except Failure Unit := do
  let owners : Std.HashMap String String := observed.foldl (fun map var => map.insert var.name var.owner) {}
  let mut graph : Std.HashMap String (List String) := {}
  let mut definitions : Std.HashMap String (List Json) := {}
  for equation in equations do
    if let some (name, false) := writtenVariable equation.lhs then
      let deps := (referenceNames (frameSymbols equation.lhs) equation.rhs).filter owners.contains
      graph := graph.insert name (sortedNames (graph[name]?.getD [] ++ deps))
      definitions := definitions.insert name (equation.rhs :: definitions[name]?.getD [])
  graph := dropRecurrences arrayed definitions graph
  if let some cycle := (cyclesOf graph).head? then
    let crossScope := cycle.any fun name => owners[name]? != owners[cycle.headD ""]?
    throw ⟨if crossScope then "circular_dependency" else "observed_cycle", " → ".intercalate cycle⟩

def showCell (name : String) (cell : List Int) : String :=
  s!"{name}[{", ".intercalate (cell.map toString)}]"

/-- §4.9.4 (Q-149): the equations writing one arrayed unknown cover its index
space exactly once (`Esm.Flatten.Regions.cover`). -/
def checkCover (indexSets : Entries) (var : Variable) (writers : List Json) : Except Failure Unit :=
  let refuse (cell : List Int) (what : String) : Except Failure Unit :=
    .error ⟨"equation_count_mismatch", s!"{showCell var.name cell} {what}: " ++ "; ".intercalate (writers.map Esm.Document.render)⟩
  match Esm.Flatten.Regions.cover (Cells.space? indexSets (var.shape?.getD []))
      (writers.map (Cells.region indexSets)) with
  | .exact | .unchecked => .ok ()
  | .gap cell => refuse cell "is written by no equation"
  | .overlap cell => refuse cell "is written twice"
  | .outside cell => refuse cell "is written outside the declared index space"

end Esm.Flattening
