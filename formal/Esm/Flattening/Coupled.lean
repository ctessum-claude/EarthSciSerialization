import Esm.Flattening.Events

/-! The system that the coupling entries rewrite, one after another. -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

structure Flat where
  decls : List Variable
  equations : List Equation
  events : Events := {}
  guesses : Entries := []
  replacements : Entries := []
  /-- Each applied entry's description, with its index: entries apply by kind
  but are reported in declaration order (esm-libraries-spec §4.7). -/
  couplingRules : List (Nat × String) := []
  /-- The coupling entries that apply nothing: their kind and what they name. -/
  opaqueReferences : List (String × String) := []
  /-- Each spelling an `operator_compose` merge deleted, onto its survivor. -/
  merged : List (String × String) := []
  /-- The operator models of the document, by path. -/
  operators : List String := []
  /-- The operator models whose equations for `_var` have been repeated. -/
  expanded : List String := []
  /-- The instances of each repeated unknown of an operator model (esm-spec §6.4), by its
  authored name: the state, and the instance for it. -/
  instances : List (String × List (String × String)) := []
  /-- A scalar state an operator model was composed onto, with the index sets the model
  declares for `_var`: the operator model, the state, and the index sets. -/
  scalarStates : List (String × String × List String) := []
  /-- Reported, not refused (`operator_compose_partial_merge`). -/
  warnings : List Json := []
  /-- §10.5: what a `variable_map` with a non-pointwise `lifting` feeds, by the
  component it feeds, and the components of a non-pointwise `operator_compose`. -/
  scalarReads : List (String × String) := []
  elementwiseOnly : List String := []

/-- Add renames to the record of merged-away names. An earlier survivor that is now
renamed moves on, and a name keeps its first record. -/
def chain (merged renames : List (String × String)) : List (String × String) :=
  let next := Std.HashMap.ofList renames.reverse
  let moved := merged.map fun (gone, survivor) => (gone, next[survivor]?.getD survivor)
  ((moved ++ renames).foldl (init := (#[], ({} : Std.HashSet String))) fun (kept, seen) (gone, survivor) =>
    if seen.contains gone then (kept, seen) else (kept.push (gone, survivor), seen.insert gone)).1.toList

/-- Whether an entry's `lifting` is present and not pointwise. -/
def nonPointwise (index : Nat) (entry : Json) : Except Failure Bool :=
  match get entry "lifting" with
  | none | some .null | some (.str "pointwise") => .ok false
  | some (.str name) =>
    if ["broadcast", "mean", "integral"].contains name then .ok true
    else .error (invalid s!"coupling[{index}] has an unknown lifting {name}")
  | _ => .error (invalid s!"coupling[{index}] has a lifting that is not a name")

/-- Map every name of the system's equations, declarations, events and guesses. -/
def Flat.mapNames (f : NameMap) (flat : Flat) : Except Failure Flat :=
  return { flat with
    equations := ← flat.equations.mapM (Equation.mapNames f)
    decls := ← flat.decls.mapM (Variable.mapNames f)
    events := ← flat.events.mapNames f
    guesses := ← flat.guesses.mapM fun (name, value) => do
      let name ← match ← f.ref [] name with
        | .str name => pure name
        | _ => throw (invalid s!"a guess for {name}, which is not a variable")
      return (name, ← mapExpr f .value value) }

/-- Append new equations within each top-level slot, preserving order. -/
def appendInSlots (roots : List String) (equations added : List Equation) : List Equation :=
  if added.isEmpty then equations
  else
    let add := fun (slots : Std.HashMap String (List Equation)) (equation : Equation) =>
      let root := rootOf equation.slot
      slots.insert root (equation :: slots[root]?.getD [])
    let slots := added.foldl add (equations.foldl add {})
    roots.flatMap fun root => (slots[root]?.getD []).reverse

/-- §10.3, §10.4 (Q-63, Q-127): a coupling-authored expression (a `variable_map`
transform, a `couple` connector expression) may name the independent variable
unscoped; any other bare name is `undefined_variable` at `site`. -/
def qualifyScoped (names : Std.HashSet String) (time site : String) (rename : String → String) :
    NameMap where
  ref bound name := do
    if Esm.Flatten.isLoop bound name || name == time then return .str name
    -- A spelling an operator_compose merged away reads its survivor (§4.7.1 step 4).
    if names.contains name then return .str (rename name)
    throw ⟨Esm.Flatten.unresolvedCode name, s!"{site}: {name}"⟩
  key own name := do
    if Esm.Flatten.isLoop own name || !name.contains '.' then return .str name
    if names.contains name then return .str (rename name)
    throw ⟨"unresolved_scoped_ref", s!"{site}: {name}"⟩

/-- The coupling kinds that change no equation, each with the field that names what it
refers to. The flattened system records them in its metadata (esm-libraries-spec
§4.7.4). -/
def opaqueKinds : List (String × String) :=
  [("operator_apply", "operator"), ("callback", "callback_id"), ("event", "event_type")]

/-- Record an entry of an opaque kind; any other entry is left alone. -/
def recordOpaque (index : Nat) (flat : Flat) (entry : Json) : Flat :=
  match get entry "type" >>= string? with
  | some kind => match opaqueKinds.lookup kind with
    | some field =>
      let name := (get entry field >>= string?).getD ""
      { flat with
        couplingRules := flat.couplingRules ++ [(index, s!"{kind}({name})")]
        opaqueReferences := flat.opaqueReferences ++ [(kind, name)] }
    | none => flat
  | none => flat

end Esm.Flattening
