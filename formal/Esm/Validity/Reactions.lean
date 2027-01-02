import Esm.Validity.Sites

/-! # Reaction systems (esm-spec §7) -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (entries get string?)
open Esm.Scoping (mentionsOp writtenVariable)

/-- The two sides of a reaction. -/
def reactionSides : List String := ["substrates", "products"]

/-- A reaction must have a substrate or a product. -/
def nullReactionFindings (component : Component) : List Finding :=
  (items component.node "reactions").filterMap fun (reaction, index) =>
    if reactionSides.all fun side => (items reaction side).isEmpty then
      some ⟨"null_reaction", component.at ["reactions", index], [], []⟩
    else none

/-- Each species of a reaction must be declared by its reaction system. -/
def speciesFindings (component : Component) : List Finding :=
  (items component.node "reactions").flatMap fun (reaction, index) =>
    reactionSides.flatMap fun side => (items reaction side).filterMap fun (entry, position) => do
      let name ← get entry "species" >>= string?
      guard ((entries component.node "species").lookup name).isNone
      return ⟨"undefined_species", component.at ["reactions", index, side, position, "species"],
        [("species", .str name)], [component.qualify name]⟩

/-- A reaction system has no initial conditions of its own (§7.4, §11.4.1): a model gives
them, by scoped reference. -/
def reactionInitialFindings (component : Component) : List Finding :=
  if !component.reaction then [] else
    (component.equationsIn "constraint_equations").filterMap fun equation =>
      if equation.isInitial then
        some ⟨"ic_in_reaction_system", equation.path,
          [("species", ((Esm.Scoping.arguments equation.lhs).bind (·.head?)).getD .null)], []⟩
      else none

/-- The species whose amount a reaction of the component changes: those on either side,
without the `constant` ones, which keep their amount. -/
def Component.participants (component : Component) : List String :=
  let named := (items component.node "reactions").flatMap fun (reaction, _) =>
    reactionSides.flatMap fun side => (items reaction side).filterMap fun (entry, _) =>
      get entry "species" >>= string?
  named.eraseDups.filter fun name =>
    match ((entries component.node "species").lookup name).bind (get · "constant") with
    | some (.bool true) => false
    | _ => true

/-- The pairs of systems that an `operator_compose` entry names. -/
def composedPairs (document : Json) : List (String × String) :=
  (items document "coupling").filterMap fun (entry, _) =>
    match get entry "type", get entry "systems" with
    | some (.str "operator_compose"), some (.arr [.str a, .str b]) => some (a, b)
    | _, _ => none

/-- A species changed by a reaction must not also have a derivative equation in a model,
unless one `operator_compose` entry names both components, which adds the two
(esm-libraries-spec §4.7.5, "Conflict detection"). `derivatives` are the flat names that
each top-level model differentiates. Reported once for each species, at the document. -/
def conflictingDerivatives (scope : Scope) (derivatives : List (String × String)) : List String :=
  let composed := composedPairs scope.document
  let reacting := Std.HashMap.ofList <| scope.components.flatMap fun component =>
    if component.reaction then component.participants.map fun name =>
      (component.qualify name, component.path.headD "")
    else []
  ((derivatives.filter fun (root, name) => match reacting[name]? with
    | some other => !composed.contains (root, other) && !composed.contains (other, root)
    | none => false).map Prod.snd).eraseDups

end Esm.Validity
