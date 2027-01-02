import Esm.Validity.Faq

/-! # Refusals of the build

Rules that read the whole flattened system or the values of keys, so a validator does not
report them (esm-spec §9.6.11, "When the shape checks run"; CONFORMANCE_SPEC §5.5.8). An
evaluator gives no value for a document that breaks one. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (arguments opName)

/-! ## Arrays without index sets -/

/-- Whether an expression is, or combines element by element, an array that has no index
sets: a literal array, an operator that arranges cells by position, or a `faq` with an
output index that does not range over an index set. Nothing says which element of such an
array a cell reads (§9.6.11, "Anonymous arrays"). -/
partial def isAnonymous (expr : Json) : Bool :=
  match opName expr with
  | some "const" => match get expr "value" with
    | some (.arr _) => true
    | _ => false
  | some "faq" => match get expr "output_idx" with
    | some (.arr outputs) => outputs.any fun output =>
        ((string? output).bind (rangeSet expr)).isNone
    | _ => false
  | some op =>
    if ["reshape", "transpose", "concat", "makearray"].contains op then true
    else if op == "broadcast" || [1, 2, 3].any (Esm.Expr.broadcastArity op) then
      ((arguments expr).getD []).any isAnonymous
    else false
  | none => false

/-- A definition reads an argument in a value position as one number for each cell, so the
argument must be a scalar or an array over index sets (`array_shape_mismatch`, §9.6.11).
`valueArguments` gives the arguments that the call expanded at a node reads so. -/
partial def holdsAnonymousArgument (valueArguments : Json → List Json) (expr : Json) : Bool :=
  (valueArguments expr).any isAnonymous ||
    match expr with
    | .arr values => values.any (holdsAnonymousArgument valueArguments)
    | .obj fields => fields.any fun (_, value) => holdsAnonymousArgument valueArguments value
    | _ => false

/-! ## Join keys -/

/-- Whether a join key names nothing: no range symbol, no index set that a range draws,
and no column over one. -/
def keyUnresolved (scope : Scope) (component : Component) (faq : Json) (key : String) : Bool :=
  ((entries faq "ranges").lookup key).isNone && (drawnBy faq key).isEmpty &&
    !((scope.find component key).any fun column => match column.shape with
      | [set] => !(drawnBy faq set).isEmpty
      | _ => false)

/-- The type of the keys of an index set named directly: `"integer"` or `"string"`, when
all are of one type. The keys of an interval are its integers. -/
def keyType (scope : Scope) (faq : Json) (key : String) : Option String := do
  let set ← scope.indexSets[← directSet faq key]?
  match ← get set "kind" >>= string? with
  | "interval" => return "integer"
  | "categorical" =>
    let .arr members ← get set "members" | none
    if members.all (fun member => (string? member).isSome) then return "string"
    else if members.all (fun | .num (.int _) => true | _ => false) then return "integer" else none
  | _ => none

/-- The faults of the key pairs of a `faq` (CONFORMANCE_SPEC §5.5.8). A key must name
something; a right key may name nothing in a node with one range, where the pair couples
nothing. The two keys of a pair must have a type in common. -/
def pairFaults (scope : Scope) (component : Component) (faq : Json) : List String :=
  (items faq "join").flatMap fun (clause, _) => (joinPairs clause).flatMap fun
    | [left, right] =>
      let lone := (entries faq "ranges").length ≤ 1
      if keyUnresolved scope component faq left ||
          (keyUnresolved scope component faq right && !lone) then ["E_TREEWALK_JOIN_UNKNOWN_KEY"]
      else match keyType scope faq left, keyType scope faq right with
        | some first, some second => if first == second then [] else ["E_TREEWALK_JOIN_KEY_TYPE"]
        | _, _ => []
    | _ => []

/-- **The refusals of a build that this file states**, for the document with the calls of
its defined operators expanded. -/
def buildFindings (valueArguments : Json → List Json) (document : Json) : List Finding :=
  let scope := Scope.of document [document]
  (scope.components.flatMap Component.equations).flatMap fun equation =>
    let place := equation.path ++ ["rhs"]
    (if holdsAnonymousArgument valueArguments equation.rhs then
        [⟨"array_shape_mismatch", place, [], []⟩] else []) ++
      (((nodesOf "faq" equation.rhs).flatMap (pairFaults scope equation.component)).eraseDups.map
        fun code => ⟨code, place, [], []⟩)

end Esm.Validity
