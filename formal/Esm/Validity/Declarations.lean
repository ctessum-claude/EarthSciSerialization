import Esm.Validity.Document

/-! # Declared names and values (esm-spec §4.9.1, §6.3)

Rules that a declaration breaks by itself, whatever the equations say. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)

/-! ## Keys that scoped references walk -/

/-- A map whose keys are segments of scoped references, with its place. -/
abbrev WalkedMap := List String × List String

/-- The walked maps of a component: those that declare names and `subsystems`. -/
def Component.walkedMaps (component : Component) : List WalkedMap :=
  (["subsystems", "variables", "species", "parameters"].map fun key =>
    (component.at [key], (entries component.node key).map Prod.fst))

/-- The maps whose keys scoped references walk (§4.9.1.3): `models`, `reaction_systems`
and `coupling_roles`, and the `subsystems`, `variables`, `species` and `parameters` of
every component. Other maps, such as `index_sets` and `operators`, are not walked, and
their keys may contain a `.`. -/
def walkedMaps (document : Json) : List WalkedMap :=
  (["models", "reaction_systems", "coupling_roles"].map fun key =>
    ([key], (entries document key).map Prod.fst)) ++
    (components document).flatMap Component.walkedMaps

/-- A walked key must not be empty (`empty_declaration_key`) and must not contain a `.`
(`dotted_declaration_key`): a reference could not reach it. -/
def keyFault (key : String) : Option String :=
  if key.isEmpty then some "empty_declaration_key"
  else if key.contains '.' then some "dotted_declaration_key"
  else none

/-- The findings of `keyFault` over every walked map (§4.9.1.3, §4.9.1.6). -/
def keyFindings (document : Json) : List Finding :=
  (walkedMaps document).flatMap fun (place, keys) => keys.filterMap fun key =>
    (keyFault key).map fun code => ⟨code, place ++ [key], [("name", .str key)], []⟩

/-- A model and a reaction system must not have one key (§4.9.1.4): a scoped reference
could not tell which it starts from. Reported at the reaction system. -/
def sharedKeyFindings (document : Json) : List Finding :=
  let models := (entries document "models").map Prod.fst
  ((entries document "reaction_systems").map Prod.fst).filterMap fun key =>
    if models.contains key then
      some ⟨"duplicate_component_key", ["reaction_systems", key], [("name", .str key)], []⟩
    else none

/-- The independent variable must not contain a `.` (§4.9.1.5): it could spell the flat
name of a declared variable. -/
def timeNameFindings (document : Json) : List Finding :=
  let time := timeName document
  if time.contains '.' then
    [⟨"dotted_independent_variable", ["domain", "independent_variable"], [("name", .str time)], []⟩]
  else []

/-- The rules about names that a loader applies before it resolves any reference. -/
def nameFindings (document : Json) : List Finding :=
  keyFindings document ++ sharedKeyFindings document ++ timeNameFindings document

/-- **A document passes these rules exactly when its names can be walked**: no walked key
is empty or has a `.`, no key names both a model and a reaction system, and the
independent variable has no `.`. -/
theorem nameFindings_eq_nil_iff (document : Json) :
    nameFindings document = [] ↔
      (∀ place ∈ walkedMaps document, ∀ key ∈ place.2, key.isEmpty = false ∧ key.contains '.' = false) ∧
      (∀ key ∈ (entries document "reaction_systems").map Prod.fst,
        key ∉ (entries document "models").map Prod.fst) ∧
      (timeName document).contains '.' = false := by
  simp only [nameFindings, List.append_eq_nil_iff, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [keyFindings, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff, Option.map_eq_none_iff]
    refine forall₂_congr fun place _ => forall₂_congr fun key _ => ?_
    unfold keyFault
    cases key.isEmpty <;> cases key.contains '.' <;> simp
  · simp only [sharedKeyFindings, List.filterMap_eq_nil_iff, List.contains_iff_mem]
    refine forall₂_congr fun key _ => ?_
    split <;> simp_all
  · simp only [timeNameFindings]
    split <;> simp_all

/-! ## Reserved names -/

/-- The names no declaration may have (§4.9.1.1): the independent variable, whatever the
document calls it, and the placeholder `_var`. Both are read by name in every component,
so the declaration would be unreachable. -/
def reservedNames (document : Json) : List String := [timeName document, "_var"]

/-- A declared name that is reserved, in any component at any depth. -/
def reservedFindings (scope : Scope) : List Finding :=
  (scope.components.flatMap Component.declares).filterMap fun declared =>
    if (reservedNames scope.document).contains declared.name then
      some ⟨"reserved_variable_name", declared.path, [("name", .str declared.name)], []⟩
    else none

/-- **No finding exactly when no component declares a reserved name.** -/
theorem reservedFindings_eq_nil_iff (scope : Scope) :
    reservedFindings scope = [] ↔
      ∀ component ∈ scope.components, ∀ declared ∈ component.declares,
        declared.name ≠ timeName scope.document ∧ declared.name ≠ "_var" := by
  simp only [reservedFindings, List.filterMap_eq_nil_iff, List.mem_flatMap, reservedNames]
  constructor
  · intro none_ component inComponents declared inDeclares
    have := none_ declared ⟨component, inComponents, inDeclares⟩
    split at this <;> simp_all
  · rintro clean declared ⟨component, inComponents, inDeclares⟩
    have := clean component inComponents declared inDeclares
    simp [this.1, this.2]

/-! ## Inline array data -/

/-- The extent of an axis when it is known at load (§6.3): the `size` of an `interval`
set, when it is a number and no data source's `extent` gives it (§8.9.4), or the number
of members of a `categorical` set. `sourced` are the axes sized by a data source. -/
def loadExtent (sourced : List String) (scope : Scope) (axis : String) : Option Nat := do
  let set ← scope.indexSets[axis]?
  match ← get set "kind" >>= string? with
  | "interval" =>
    if sourced.contains axis then none
    else match ← get set "size" with
      | .num (.int size) => some size.toNat
      | _ => none
  | "categorical" => match ← get set "members" with
    | .arr members => some members.length
    | _ => none
  | _ => none

/-- Whether nested arrays have the given extents, outermost first, with a number at the
end of every branch. -/
def fits : List Nat → Json → Bool
  | [], .num _ => true
  | extent :: rest, .arr values => values.length == extent && values.all (fits rest)
  | _, _ => false

/-- Inline array data given to a variable of shape `axes` (§6.3, §6.6.2). With no shape
there is nothing to fill, which is the error `unshaped`. Otherwise, when every axis has
its extent at load, the data must have those extents (`inline_array_shape_mismatch`); when
one has not, the build decides. -/
def inlineArrayFault (unshaped : String) (extent : String → Option Nat) (axes : List String)
    (value : Json) : Option String :=
  match value with
  | .arr _ =>
    if axes.isEmpty then some unshaped
    else match axes.mapM extent with
      | some extents => if fits extents value then none else some "inline_array_shape_mismatch"
      | none => none
  | _ => none

/-- The inline array data of every declared `default`. -/
def defaultFindings (extent : String → Option Nat) (scope : Scope) : List Finding :=
  (scope.components.flatMap Component.declares).filterMap fun declared => do
    let value ← get declared.declaration "default"
    let code ← inlineArrayFault "array_default_without_shape" extent declared.shape value
    return ⟨code, declared.path ++ ["default"], [("variable", .str declared.name)], [declared.qualified]⟩

/-! ## Duplicate node names -/

/-- Every `id` on an expression node in a tree, with the place of the node. -/
partial def nodeIds : Json → List (String × List String)
  | .arr values => values.zipIdx.flatMap fun (value, index) => inside (toString index) value
  | node@(.obj fields) =>
    (if (Esm.Scoping.opName node).isSome then ((get node "id").bind string?).toList.map (·, []) else []) ++
      fields.flatMap fun (key, value) => inside key value
  | _ => []
where
  inside (key : String) (value : Json) : List (String × List String) :=
    (nodeIds value).map fun (id, place) => (id, key :: place)

end Esm.Validity
