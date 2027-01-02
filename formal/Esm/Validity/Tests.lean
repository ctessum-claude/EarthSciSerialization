import Esm.Validity.Bounds
import Esm.Validity.Declarations
import Esm.Validity.Names

/-! # Inline tests (esm-spec §6.6) -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (dotted freeNames segments)

/-- A name without the element suffix of `u[1]` or `u[1, 2]`, and whether it had one. -/
def withoutElement (name : String) : String × Bool :=
  match name.splitOn "[" with
  | [base, rest] =>
    if name.endsWith "]" && !base.isEmpty &&
        rest.toList.all (fun c => c.isDigit || [',', ' ', '-', ']'].contains c) then (base, true)
    else (name, false)
  | _ => (name, false)

#guard withoutElement "u[1]" == ("u", true)
#guard withoutElement "A.u[1,2]" == ("A.u", true)
#guard withoutElement "u" == ("u", false)

/-! ## Override keys -/

/-- The declared names that a key of `initial_conditions` or `parameter_overrides` reaches
(§6.6.2): the name itself (rule 1); else the longest dotted suffix of the key that is a
name, when every segment dropped names a component (rule 2); else every name that the key
is a dotted suffix of (rule 3). -/
def overrideTargets (scope : Scope) (key : String) : List Declared :=
  match scope.declared[key]? with
  | some exact => [exact]
  | none =>
    let parts := segments key
    let isComponent (segment : String) := scope.components.any (·.path.getLast? == some segment)
    let shorter := (List.range parts.length).tail.findSome? fun dropped =>
      if (parts.take dropped).all isComponent then scope.declared[dotted (parts.drop dropped)]? else none
    match shorter with
    | some found => [found]
    | none => (scope.declared.toList.filter fun (name, _) => name.endsWith ("." ++ key)).map Prod.snd

/-- The variable an override gives its value to, when there is one: the component's own
first. -/
def overrideTarget (scope : Scope) (component : Component) (key : String) : Option Declared :=
  match scope.declared[component.qualify key]? with
  | some own => some own
  | none => match overrideTargets scope key with
    | [target] => some target
    | _ => none

/-- An override key must reach a declared name (`unknown_override_key`). Inline array data
needs a target with a shape (`array_override_without_shape`) and must have its extents
(`inlineArrayFault`). -/
def overrideFindings (scope : Scope) (extent : String → Option Nat) (component : Component)
    (path : List String) (field : String) (overrides : Entries) (key : String) (value : Json) :
    List Finding :=
  let (name, element) := withoutElement key
  let place := path ++ [field, key]
  if (overrideTargets scope name).isEmpty then
    [⟨"unknown_override_key", place, [("key", .str key), ("field", .str field)], []⟩]
  else match overrideTarget scope component name with
    | none => []
    | some target =>
      -- The full name of the same variable, as another key, takes the place of this one.
      if name != target.qualified && (overrides.lookup target.qualified).isSome then [] else
      -- An element of an array takes one number.
      let axes := if element then [] else target.shape
      match inlineArrayFault "array_override_without_shape" extent axes value with
      | some code => [⟨code, place, [("variable", .str key)],
          if code == "inline_array_shape_mismatch" then [target.qualified] else []⟩]
      | none => []

/-! ## Assertions -/

/-- The cell a fractional position selects: the nearest, and the lower of two that are
equally near (§6.6.5). -/
def cellOf (position : Rat) : Int := (position - 1 / 2).ceil

#guard cellOf 1 == 1
#guard cellOf (3 / 2) == 1
#guard cellOf (18 / 5) == 4

/-- Whether `coords` select one cell of a field: each key is an axis of the field; on each
axis of known extent the position is inside it, and an axis without a position has one
element. -/
def coordsSelect (extent : String → Option Nat) (axes : List String) (coords : Entries) : Bool :=
  coords.all (fun (axis, _) => axes.contains axis) && axes.all fun axis =>
    match extent axis, coords.lookup axis with
    | some size, some (.num position) =>
      let cell := cellOf (numberValue position)
      1 ≤ cell && cell ≤ size
    | some size, none => size ≤ 1
    | _, _ => true

/-- Every name that a `reference` expression reads is an axis of the asserted variable, a
name that the component may read, or a dotted suffix of exactly one declared name
(§6.6.5). -/
def referenceFindings (scope : Scope) (component : Component) (path : List String)
    (assertion : Json) (axes : List String) : List Finding :=
  match field? assertion "reference" with
  | some reference =>
    if (get reference "type" >>= string?) == some "from_file" then []
    else
      let suffixes := (freeNames [] reference).filter fun name => (overrideTargets scope name).length == 1
      nameFindingsAt scope
        { component, path := path ++ ["reference"], expr := reference, free := axes ++ suffixes }
  | none => []

/-- The findings of an assertion on a variable (§6.6.3, §6.6.5). A plain name must be
declared by the component. An array needs `coords`, `reduce` or an element name to give
one number, and a scalar must have none of them (`assertion_rank_mismatch`). -/
def assertionFindings (scope : Scope) (extent : String → Option Nat) (component : Component)
    (path : List String) (assertion : Json) : List Finding :=
  match get assertion "variable" >>= string? with
  | none => []
  | some written =>
    let (name, element) := withoutElement written
    let about : Entries := [("variable", .str name)]
    let target := scope.find component name
    let time := scope.time
    -- A reference is a function of position only, unless an axis has the time's name.
    let timed := match field? assertion "reference", target with
      | some reference, some target =>
        if (get reference "type" >>= string?) != some "from_file" && !target.shape.contains time &&
            (freeNames [] reference).contains time then
          [⟨"reference_mentions_time", path ++ ["reference"], [("variable", .str time)], []⟩]
        else []
      | _, _ => []
    timed ++ referenceFindings scope component path assertion ((target.map (·.shape)).getD []) ++
      if name.contains '.' then []
      else if !component.declaresName name then
        [⟨"undefined_variable", path ++ ["variable"], about, [component.qualify name]⟩]
      else if element then []
      else
        let axes := (target.map (·.shape)).getD []
        let selects := (field? assertion "coords").isSome || (field? assertion "reduce").isSome
        if axes.isEmpty == selects then
          [⟨"assertion_rank_mismatch", path, about, [component.qualify name]⟩]
        else match field? assertion "coords" with
          | some (.obj coords) => if coordsSelect extent axes coords then []
            else [⟨"assertion_coords_invalid", path, about, [component.qualify name]⟩]
          | _ => []

/-- The findings of the inline tests of a component. -/
def testFindings (scope : Scope) (extent : String → Option Nat) (component : Component) : List Finding :=
  (items component.node "tests").flatMap fun (test, index) =>
    let path := component.at ["tests", index]
    (["initial_conditions", "parameter_overrides"].flatMap fun field =>
      (entries test field).flatMap fun (key, value) =>
        overrideFindings scope extent component path field (entries test field) key value) ++
    (items test "assertions").flatMap fun (assertion, position) =>
      assertionFindings scope extent component (path ++ ["assertions", position]) assertion

end Esm.Validity
