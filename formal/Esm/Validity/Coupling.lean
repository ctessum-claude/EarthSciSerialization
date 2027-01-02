import Esm.Coupling.Compose
import Esm.Units.Canonical
import Esm.Validity.Names

/-! # Coupling entries (esm-spec §10) -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (freeNames segments)

/-- Whether a name with a `.` is the full path of a declaration (§4.6). Coupling entries
are written from outside every component, so nothing in them is relative. -/
def Scope.names (scope : Scope) (reference : String) : Bool :=
  scope.declared.contains reference || scope.namesInstance reference

/-- The systems an entry names must be components of the document (`undefined_system`). -/
def systemFindings (scope : Scope) (entry : Json) (index : String) : List Finding :=
  let known (name : String) := scope.components.any (·.name == name)
  (((get entry "systems").map strings).getD []).filterMap fun name =>
    if known name then none
    else some ⟨"undefined_system", ["coupling", index, "systems"], [("system", .str name)], []⟩

/-- The ends of a `variable_map` must be declarations (`unresolved_scoped_ref`). -/
def endFindings (scope : Scope) (entry : Json) (index : String) : List Finding :=
  ["from", "to"].filterMap fun side => do
    let reference ← get entry side >>= string?
    guard !(scope.names reference)
    return ⟨"unresolved_scoped_ref", ["coupling", index, side], [("reference", .str reference)], []⟩

/-- The names of a connector expression or of a `transform` expression (§10.3, §10.4): a
plain name must be a loop symbol or time (`undefined_variable`), and any other a
declaration (`unresolved_scoped_ref`). -/
def connectorFindings (scope : Scope) (path : List String) (expr : Json) : List Finding :=
  (freeNames [] expr).eraseDups.filterMap fun name =>
    if name == scope.time || (name.contains '.' && scope.names name) then none
    else some ⟨Esm.Flatten.unresolvedCode name, path, [("variable", .str name)], []⟩

/-- A `variable_map` with the transform `identity` joins two variables of one unit: when
both declare a unit, the units are the same (`domain_unit_mismatch`). Units are compared as
their canonical strings (§4.8.2), so `K` and `degC` differ. -/
def identityFindings (scope : Scope) (entry : Json) (index : String) : List Finding :=
  let fault : Option Finding := do
    guard ((get entry "type" >>= string?) == some "variable_map" &&
      (get entry "transform" >>= string?) == some "identity")
    let unitsOf (side : String) : Option String := do
      let declared ← scope.declared[← get entry side >>= string?]?
      let units ← get declared.declaration "units" >>= string?
      guard !units.isEmpty
      return Esm.Units.canon units
    let source ← unitsOf "from"
    let target ← unitsOf "to"
    guard (source != target)
    return ⟨"domain_unit_mismatch", ["coupling", index],
      [("from_units", .str source), ("to_units", .str target)], []⟩
  fault.toList

/-- Each key and value of the `translate` of an `operator_compose`, once qualified with its
system (`Esm.Coupling.Compose.qualify`), names a declaration, or is the placeholder as a
value (`unresolved_scoped_ref`, §10.2). -/
def translateFindings (scope : Scope) (entry : Json) (index : String) : List Finding :=
  match (get entry "systems").map strings with
  | some [first, second] =>
    let finding (written name : String) : Option Finding :=
      if scope.names name then none
      else some ⟨"unresolved_scoped_ref", ["coupling", index], [("reference", .str written)], []⟩
    (entries entry "translate").flatMap fun (key, value) =>
      let source := finding key (Esm.Coupling.Compose.qualify first key)
      let target := ((string? value).orElse fun _ => get value "var" >>= string?).bind fun name =>
        if Esm.Coupling.Compose.isPlaceholder second name then none
        else finding name (Esm.Coupling.Compose.qualify second name)
      source.toList ++ target.toList
  | _ => []

/-- The findings of every coupling entry. A coupling library names roles instead of
systems and has rules of its own (§10.9). -/
def couplingFindings (scope : Scope) : List Finding :=
  if (get scope.document "coupling_roles").isSome then [] else
  (items scope.document "coupling").flatMap fun (entry, index) =>
    systemFindings scope entry index ++ endFindings scope entry index ++
      identityFindings scope entry index ++ translateFindings scope entry index ++
      ((items ((get entry "connector").getD .null) "equations").flatMap fun (equation, position) =>
        match field? equation "expression" with
        | some expr => connectorFindings scope ["coupling", index, "connector", "equations", position, "expression"] expr
        | none => []) ++
      match get entry "transform" with
      | some transform@(.obj _) => connectorFindings scope ["coupling", index, "transform"] transform
      | _ => []

end Esm.Validity
