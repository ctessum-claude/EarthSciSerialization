import Esm.Flattening.Coupled
import Esm.Flattening.Cells

/-! Checks of a flattened system: conflicting derivatives, cycles of observed unknowns and the cells each equation writes. -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

def sortedNames (names : List String) : List String :=
  names.eraseDups.mergeSort (fun a b => decide (a ≤ b))

/-- esm-libraries-spec §4.7.5, "Conflict detection". A tendency whose component an
`operator_compose` composes with the species' reaction system is not a conflict:
the composition sums the two (QUESTIONS.md Q-156). -/
def checkReactionConflicts (composed : List (String × String)) (components : List Component)
    (equations : List (List Equation)) : Except Failure Unit := do
  let participants := components.flatMap fun component =>
    component.payload.reactionParticipants.getD []
  let conflicts := (components.zip equations).flatMap fun (component, equations) =>
    if component.payload.reactionParticipants.isSome then []
    else
      (equations.filterMap (derivativeTarget ·.lhs)).filter fun name =>
        participants.contains name && !composed.any fun (a, b) =>
          (inSystem a component.owner && inSystem b name) || (inSystem b component.owner && inSystem a name)
  unless conflicts.isEmpty do
    throw ⟨"conflicting_derivative", ", ".intercalate (sortedNames conflicts)⟩

partial def visitObserved (graph : Std.HashMap String (List String))
    (owners : Std.HashMap String String) (ancestors : List String) (name : String) :
    StateT (Std.HashSet String) (Except Failure) Unit := do
  if ancestors.contains name then
    let cycle := name :: (ancestors.takeWhile (· != name)).reverse ++ [name]
    let crossScope := cycle.any (fun other => owners[other]? != owners[name]?)
    throw ⟨if crossScope then "circular_dependency" else "observed_cycle", " → ".intercalate cycle⟩
  if (← getThe (Std.HashSet String)).contains name then return
  for next in graph[name]?.getD [] do
    visitObserved graph owners (name :: ancestors) next
  modify fun done => done.insert name

/-- The reads an expression makes of `name` through `index`: whether each has a
subscript that is not a bare name. -/
partial def indexReads (name : String) (bound : List String) : Json → List Bool
  | tree@(.obj fields) =>
    let own := match opName tree, arguments tree with
      | some "index", some (.str operand :: subscripts) =>
        if operand == name && !Esm.Flatten.isLoop bound name then
          [subscripts.any fun subscript => (string? subscript).isNone]
        else []
      | _, _ => []
    own ++ (children fields).flatMap (indexReads name (Esm.Rewrite.loopNames fields ++ bound))
  | _ => []

/-- Drop the edges a recurrence candidate exempts (§4.9.6): an arrayed observed's
own when it reads itself through `index` (§4.3.1.1), and those inside a group of
arrayed observeds (§4.3.1.2), a strongly connected component whose every edge has
an `index` read, one of them with a subscript that is not a bare name. Whether the
recurrence is well founded is judged elsewhere. -/
partial def dropRecurrences (arrayed : String → Bool) (definitions : Std.HashMap String (List Json))
    (graph : Std.HashMap String (List String)) : Std.HashMap String (List String) :=
  let reads (source target : String) := (definitions[source]?.getD []).flatMap (indexReads target [])
  let graph := graph.map fun source targets =>
    if arrayed source && targets.contains source && !(reads source source).isEmpty then
      targets.filter (· != source)
    else targets
  let rec reach (seen : Std.HashSet String) (name : String) : Std.HashSet String :=
    (graph[name]?.getD []).foldl (init := seen) fun seen next =>
      if seen.contains next then seen else reach (seen.insert next) next
  let onCycle := (graph.toList.map Prod.fst).filterMap fun name =>
    let reached := reach {} name
    if reached.contains name then some (name, reached) else none
  let reached := Std.HashMap.ofList onCycle
  let groupOf (name : String) := (reached[name]?.map fun after =>
    onCycle.filterMap fun (other, back) => if after.contains other && back.contains name then some other else none).getD []
  let exempt := Std.HashSet.ofList ((onCycle.map Prod.fst).filter fun name =>
    let group := groupOf name
    let edges := group.flatMap fun source =>
      ((graph[source]?.getD []).filter group.contains).map (reads source)
    group.length ≥ 2 && group.all arrayed && edges.all (!·.isEmpty) && edges.any (·.any id))
  if exempt.isEmpty then graph
  else graph.map fun source targets =>
    if exempt.contains source then targets.filter fun target => !(groupOf source).contains target else targets

def checkObservedCycles (arrayed : String → Bool) (observed : List Variable)
    (equations : List Equation) : Except Failure Unit := do
  let owners : Std.HashMap String String := observed.foldl (fun map var => map.insert var.name var.owner) {}
  let mut graph : Std.HashMap String (List String) := {}
  let mut definitions : Std.HashMap String (List Json) := {}
  for equation in equations do
    if let some (name, false) := writtenVariable equation.lhs then
      let deps := (referenceNames [] equation.rhs).filter owners.contains
      graph := graph.insert name (sortedNames (graph[name]?.getD [] ++ deps))
      definitions := definitions.insert name (equation.rhs :: definitions[name]?.getD [])
  graph := dropRecurrences arrayed definitions graph
  let roots := sortedNames (Variable.keys observed)
  let _ ← (roots.forM (visitObserved graph owners [])).run {}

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
