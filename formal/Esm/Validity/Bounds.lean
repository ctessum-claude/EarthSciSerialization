import Esm.Validity.Cycles

/-! # Bounds `lb` and `ub` (esm-spec §6.3.2)

Rule 1, that every reference of a bound resolves, is part of `nameFindingsAt`. -/

namespace Esm.Validity

open Esm.Document (Json JNum)
open Esm.Rewrite.Imports (get)
open Esm.Scoping (freeNames)

/-- The exact value of a JSON number. -/
def numberValue : JNum → Rat
  | .int value => value
  | .dec negative digits exponent =>
    let magnitude : Rat := JNum.digitsVal digits * (10 : Rat) ^ (exponent + 1 - digits.length)
    if negative then -magnitude else magnitude

#guard numberValue (.dec true [2, 5] (-1)) == -1 / 4

/-- The path in the reads of observed definitions from `start` to `goal`, if there is
one: the names passed, both ends included. Only observed unknowns have reads, so the walk
stops at a state, a parameter, an algebraic unknown or a species. -/
partial def dependencePath (reads : Graph) (start goal : String) : Option (List String) :=
  (go {} start).2
where
  go (seen : Std.HashSet String) (name : String) : Std.HashSet String × Option (List String) :=
    if name == goal then (seen, some [name])
    else if seen.contains name then (seen, none)
    else (reads[name]?.getD []).foldl (init := (seen.insert name, none)) fun (seen, found) next =>
      match found with
      | some path => (seen, some path)
      | none => let (seen, rest) := go seen next; (seen, rest.map (name :: ·))

/-- The findings of the references of one bound: each must be scalar or have the bounded
variable's shape (rule 2), and must not depend on the bounded variable (rule 3). -/
def boundReferenceFindings (scope : Scope) (reads : Graph) (bounded : Declared) (side : String)
    (bound : Json) : List Finding :=
  (freeNames [] bound).eraseDups.flatMap fun name => match scope.find bounded.owner name with
    | none => []
    | some referenced =>
      let finding (code : String) (names : List String) : Finding :=
        ⟨code, bounded.path ++ [side],
          [("variable", .str bounded.name), ("bound", .str side), ("reference", .str name)], names.eraseDups⟩
      let shape := if referenced.shape.isEmpty || referenced.shape == bounded.shape then []
        else [finding "variable_bound_shape_mismatch" [bounded.qualified, referenced.qualified]]
      let circular := (dependencePath reads referenced.qualified bounded.qualified).toList.map fun path =>
        finding "variable_bound_circular" (bounded.qualified :: path)
      shape ++ circular

/-- Two number bounds must not be the wrong way round (rule 4); equal ones are legal. -/
def invertedFindings (bounded : Declared) : List Finding :=
  match get bounded.declaration "lb", get bounded.declaration "ub" with
  | some (.num lower), some (.num upper) =>
    if numberValue upper < numberValue lower then
      [⟨"variable_bounds_inverted", bounded.path,
        [("variable", .str bounded.name), ("lb", .num lower), ("ub", .num upper)], [bounded.qualified]⟩]
    else []
  | _, _ => []

/-- Rules 2 to 4 for one variable. -/
def boundFindings (scope : Scope) (reads : Graph) (bounded : Declared) : List Finding :=
  (["lb", "ub"].flatMap fun side => match field? bounded.declaration side with
    | some bound => boundReferenceFindings scope reads bounded side bound
    | none => []) ++ invertedFindings bounded

end Esm.Validity
