import Esm.Rewrite.Imports
import Esm.Document.Source.Keys

/-! Joining the definitions of several scopes in one `operators` block (esm-spec §9.6.4
rules 1 and 7). A component is written with one block, which holds the definitions of its
subsystems too. -/

namespace Esm.Rewrite.Registry

open Esm.Document (Json)
open Imports

/-- A scope and the definitions it holds. Every reference in the scope, and every one in
a body of these definitions, names one of them. -/
structure Owner where
  path : List String
  definitions : Entries
  deriving Inhabited

/-- Every reference in an expression, or in a tree that holds expressions, given the name
`rename` maps its name to. -/
partial def mapReferences (rename : String → String) : Json → Json
  | .arr items => .arr (items.map (mapReferences rename))
  | node@(.obj fields) =>
    let isReference := (get node "op" >>= string?) == some "apply_operator"
    .obj (fields.map fun (key, value) => (key,
      match key, value with
      | "attrs", _ => value
      | "name", .str name => if isReference then .str (rename name) else value
      | _, _ => mapReferences rename value))
  | leaf => leaf

/-- The definitions a definition's body names. -/
def callees (definition : Json) : List String :=
  ((referenceSites definition).filterMap fun site => get site "name" >>= string?).eraseDups

/-- A definition as the join compares it: the order of its keys, and whether only a
reference reaches it, make no difference. -/
def comparable (definition : Json) : Json := sorted (remove definition "reference_only")
where
  sorted : Json → Json
    | .arr items => .arr (items.attach.map fun ⟨item, _⟩ => sorted item)
    | .obj fields => .obj (Esm.Document.Source.sortKeys
        (fields.attach.map fun ⟨(key, value), _⟩ => (key, sorted value)))
    | leaf => leaf
  termination_by value => sizeOf value
  decreasing_by
    · simp_wf; have := List.sizeOf_lt_of_mem ‹_›; omega
    · simp_wf; have := List.sizeOf_lt_of_mem ‹_›; simp at this; omega

/-- The names that cannot be shared: those with different definitions, those `reserved`
for a `match` rule of the component, and every name whose definition reaches one of them. -/
def colliding (owners : List Owner) (reserved : List String) : List String :=
  let entries := owners.flatMap (·.definitions)
  let names := (entries.map Prod.fst).eraseDups
  let differs name :=
    ((entries.filter (·.1 == name)).map (comparable ·.2)).eraseDups.length > 1
  let reaches found := names.filter fun name => found.contains name ||
    entries.any fun (other, definition) => other == name && (callees definition).any found.contains
  (List.range names.length).foldl (fun found _ => reaches found)
    (names.filter fun name => reserved.contains name || differs name)

/-- The names given so far. -/
structure Naming where
  /-- The new name of an owner's definition. -/
  given : List ((Nat × String) × String) := []
  /-- A new name, the name it replaces, and the definition as it is compared. -/
  entries : List (String × String × Json) := []
  used : List String

private def available (used : List String) (base : String) : String :=
  go (used.length + 1) 2 base
where
  go : Nat → Nat → String → String
    | 0, _, name => name
    | fuel + 1, suffix, name =>
      if used.contains name then go fuel (suffix + 1) s!"{base}_{suffix}" else name

/-- Name one owner's definition of a colliding name: after the first owner whose
definition is the same once the references inside both are renamed. The colliding
definitions it names are named first, in the order of their names, and so are the
definitions of the same name that earlier owners hold. -/
partial def settle (owners : Array Owner) (collisions : List String) (index : Nat)
    (name : String) : StateM Naming Unit := do
  for earlier in List.range (index + 1) do
    if (← get).given.any (·.1 == (earlier, name)) then continue
    let some owner := owners[earlier]? | continue
    let some definition := owner.definitions.lookup name | continue
    let inner := (callees definition).filter collisions.contains
    for callee in inner.mergeSort (fun a b => decide (a ≤ b)) do
      settle owners collisions earlier callee
    let given := (← get).given
    let renamed := mapReferences (fun callee => (given.lookup (earlier, callee)).getD callee) definition
    match (← get).entries.find? fun (_, old, entry) => old == name && comparable entry == comparable renamed with
    | some (shared, _, _) => modify fun names => { names with given := names.given ++ [((earlier, name), shared)] }
    | none => modify fun names =>
        let fresh := available names.used s!"{".".intercalate owner.path}.{name}"
        { given := names.given ++ [((earlier, name), fresh)]
          entries := names.entries ++ [(fresh, name, renamed)]
          used := fresh :: names.used }

/-- One block for the definitions of `owners`, which come in document order, with the
renames of each owner's references (§9.6.4 rule 7). Equal definitions of one name are
written once. Different ones are each renamed `<owner's path>.<name>`, after the first
owner that holds the definition, with `_2`, `_3`, … appended when the name is taken. -/
def join (owners : List Owner) (reserved : List String := []) : Entries × List Renames :=
  let collisions := colliding owners reserved
  let names := ((owners.flatMap (·.definitions)).map Prod.fst).eraseDups
  let kept := names.filter (!collisions.contains ·)
  let (_, naming) := (collisions.forM (settle owners.toArray collisions (owners.length - 1))).run
    { used := reserved ++ kept }
  let entries := names.flatMap fun name =>
    if collisions.contains name then
      naming.entries.filterMap fun (fresh, old, definition) => if old == name then some (fresh, definition) else none
    else ((owners.flatMap (·.definitions)).lookup name).toList.map (name, ·)
  (entries, owners.zipIdx.map fun (_, index) =>
    naming.given.filterMap fun ((owner, name), fresh) => if owner == index then some (name, fresh) else none)

private def definitionsOf (component : Json) : Entries := entries component "operators"

/-- The scopes of a component that hold definitions: its own, named after it, and each
subsystem at any depth, named by its path below the component. -/
partial def scopes (path : List String) (component : Json) : List (List String × Entries) :=
  (path, definitionsOf component) ::
    (entries component "subsystems").flatMap fun (name, child) => scopes (path ++ [name]) child

private partial def renameScopes (renames : List (List String × Renames)) (path : List String)
    (component : Json) : Json :=
  let rename := renamed ((renames.lookup path).getD [])
  .obj ((objectFields component).filterMap fun (key, value) =>
    if key == "operators" then none
    else some (key, if key == "subsystems" then
        .obj ((objectFields value).map fun (name, child) => (name, renameScopes renames (path ++ [name]) child))
      else mapReferences rename value))

/-- A component with the definitions of its subsystems in its own block (§9.6.4 rule 1),
and the renames in each of its scopes, by path. `authored` names the definitions the
component wrote itself, which come first and in their order; the others follow in the
order of their names. One that only a subsystem holds is marked `reference_only`, since
no call of the component's may find it. `rules` names the component's `match` rules,
which keep their names. -/
def withSubsystems (name : String) (component : Json) (authored rules : List String) :
    Json × List (List String × Renames) :=
  let own := definitionsOf component
  let (ownRules, shared) := own.partition fun (key, _) => rules.contains key
  let inner := (scopes [] component).drop 1
  let owners := ⟨[name], shared⟩ :: inner.map fun (path, definitions) => Owner.mk path definitions
  let (joined, renames) := join owners rules
  let ownRenames := renames.headD []
  let owned := shared.map (renamed ownRenames ·.1)
  let joined := joined.map fun (key, definition) =>
    (key, if owned.contains key then definition else set definition "reference_only" (.bool true))
  let all := ownRules.map (fun (key, rule) => (key, mapReferences (renamed ownRenames) rule)) ++ joined
  let first := authored.filterMap fun key =>
    let key := renamed ownRenames key
    (all.lookup key).map (key, ·)
  let rest := (all.filter fun (key, _) => !(first.any (·.1 == key))).mergeSort fun a b => decide (a.1 ≤ b.1)
  let scopeRenames := ([], ownRenames) :: (inner.map (·.1)).zip (renames.drop 1)
  let result := renameScopes scopeRenames [] component
  (if all.isEmpty then result else set result "operators" (.obj (first ++ rest)), scopeRenames)

end Esm.Rewrite.Registry
