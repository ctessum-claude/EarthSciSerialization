import Esm.Flattening.Coupled
import Esm.Flattening.Lift

/-! The pointwise lift (esm-libraries-spec §4.7.5) and the elementwise lift (esm-spec §9.6.11) of whole equations. -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- The two lifts, on the coupled equations (esm-libraries-spec §4.7.5: after step
3, before step 3a). `states` are the state variables that declare no shape and
that no equation writes element by element. -/
def liftPointwise (system : Shapes.System) (indexSets : Entries) (flat : Flat)
    (states : List Variable) (equations : List Equation) : Except Failure (Lift.Result × List Equation) := do
  let derivatives := Std.HashMap.ofList (equations.filterMap fun equation =>
    (scalarTarget equation.lhs "D").map (·, equation.rhs))
  -- Candidates are taken in equation order, then the states no equation has.
  let position := Std.HashMap.ofList ((equations.filterMap fun e => scalarTarget e.lhs "D").zipIdx)
  let states := states.mergeSort fun a b =>
    position[a.name]?.getD equations.length ≤ position[b.name]?.getD equations.length
  let result ← Lift.decide system {
    states := states.map fun var => ⟨var.name, rootOf var.owner, derivatives[var.name]?⟩
    indexSets, scalarReads := flat.scalarReads, elementwiseOnly := flat.elementwiseOnly }
  let grids := Std.HashMap.ofList result.grids
  let system := { system with
    applications := true
    shapes := result.grids.foldl (init := system.shapes) fun shapes (name, grid) =>
      shapes.insert name (some grid.axes) }
  let equations ← equations.mapM fun equation => do
    let some name := scalarTarget equation.lhs "D" | return equation
    let some grid := grids[name]? | return equation
    let operator := !grid.loops.isEmpty
    let grid := if operator then grid
      else Lift.Grid.fresh grid.axes (equation.lhs :: equation.contributions.map Prod.fst)
    let terms ← equation.contributions.mapM fun (expr, origins) =>
      return (← (Lift.cell system grid operator [] expr).run' {}, origins)
    let element := set equation.lhs "args" (.arr [← grid.gather (.str name) grid.axes])
    return { equation with lhs := grid.wrap element, grid }.withTerms terms
  return (result, equations)

/-- §9.6.11: the elementwise lift of a right-hand side that applies a definition to
an array, over the target's index sets, or the union of its operands' when the
target declares none. -/
def elementwiseGrid (system : Shapes.System) (declared : Option (List String)) (rhs : Json) :
    Except Failure (Option Lift.Grid) := do
  if declared == some [] then return none
  unless ← (Lift.holdsApplication system rhs).run' {} do return none
  let axes ← match declared with
    | some axes => pure axes
    | none => match ((Shapes.axes system [] rhs).run {}).1 with
      | some axes => pure axes
      | none => throw (unsupported "elementwise application beside an array whose index sets are undecided")
  return some (Lift.Grid.fresh axes [rhs])

end Esm.Flattening
