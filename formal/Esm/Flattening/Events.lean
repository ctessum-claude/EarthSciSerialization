import Esm.Flattening.Equations

/-! The events of a flattened system (esm-libraries-spec §4.7.5). Each component
contributes its events in declaration order, before its subsystems' (depth first),
with every name read in the declaring component's scope (esm-spec §5). Later
renames and replacements reach the events as they reach the equations. -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- The two event lists of a component or of the whole system, each event with the path of
the component that declares it. -/
structure Events where
  continuous : List (String × Json) := []
  discrete : List (String × Json) := []
  deriving Inhabited

def mapAffects (f : NameMap) (affects : Json) : Except Failure Json := do
  let .arr items := affects | throw (invalid "an event's affects must be an array")
  return .arr (← items.mapM fun affect => do
    rewriteExprField f (← rewriteExprField f affect "lhs" .update) "rhs" .update)

/-- Map every name of an event: its conditions, the expression of its trigger, and
both sides of its affects. -/
def mapEvent (f : NameMap) (event : Json) : Except Failure Json := do
  let event ← withField (fun
    | .arr conditions => .arr <$> conditions.mapM (mapExpr f .update)
    | _ => throw (invalid "an event's conditions must be an array")) event "conditions"
  let event ← withField (fun trigger => rewriteExprField f trigger "expression" .update) event "trigger"
  let event ← withField (mapAffects f) event "affects"
  withField (mapAffects f) event "affect_neg"

def Events.mapNames (f : NameMap) (events : Events) : Except Failure Events :=
  let map := List.mapM fun (owner, event) => return (owner, ← mapEvent f event)
  return ⟨← map events.continuous, ← map events.discrete⟩

/-- The events of the components, in order, each in its component's scope. -/
def readEvents (names : Esm.Flatten.Registry) (components : List Component) : Except Failure Events := do
  let read ← components.mapM fun component =>
    let owned := List.map (component.owner, ·)
    Events.mapNames (qualify names component.path) ⟨owned component.payload.continuous, owned component.payload.discrete⟩
  return ⟨read.flatMap (·.continuous), read.flatMap (·.discrete)⟩

end Esm.Flattening
