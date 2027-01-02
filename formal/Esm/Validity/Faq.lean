import Esm.Expr.Core
import Esm.Validity.Cycles

/-! # Nodes that the schema admits and the semantics does not

Output indices and ranges of a `faq` (esm-spec §4.3.1), its join keys (CONFORMANCE_SPEC
§5.5.8), and the operator of a `broadcast` (§4.3.4). Each is reported at the field of the
document that holds the whole expression, once for each code. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (arguments freeNames opName)

/-- Every node with operator `name` in an expression, outermost first. -/
partial def nodesOf (name : String) : Json → List Json
  | .arr values => values.flatMap (nodesOf name)
  | node@(.obj fields) => (if opName node == some name then [node] else []) ++
      fields.flatMap fun (_, value) => nodesOf name value
  | _ => []

/-- The index set that a loop symbol ranges over, when its range is `{"from": set}`. -/
def rangeSet (faq : Json) (symbol : String) : Option String :=
  (entries faq "ranges").lookup symbol >>= (get · "from") >>= string?

/-- The symbols of `output_idx`. -/
def outputSymbols (faq : Json) : List String := ((get faq "output_idx").map strings).getD []

/-- The kind of a declared index set. -/
def Scope.kindOf (scope : Scope) (set : String) : Option String :=
  scope.indexSets[set]? >>= (get · "kind") >>= string?

/-! ## Output indices and ranges -/

/-- A value invention finds its own values: `distinct: true`, or a `distinct` body. -/
def inventsValues (faq : Json) : Bool :=
  (match get faq "distinct" with | some (.bool true) => true | _ => false) ||
    (get faq "expr").any fun body => opName body == some "distinct"

/-- A symbol names one loop, so `output_idx` names it once (`repeated_output_index`).
Every output symbol has a range (`output_index_without_range`), unless the node has a
`key` or invents its values, and so gives its own extent. -/
def outputFaults (faq : Json) : List String :=
  let outputs := outputSymbols faq
  (if outputs.Nodup then [] else ["repeated_output_index"]) ++
    (if (get faq "key").isSome || inventsValues faq ||
        outputs.all (fun symbol => ((entries faq "ranges").lookup symbol).isSome) then []
      else ["output_index_without_range"])

/-- Every `from` names a declared index set (`undefined_index_set`). A document that
declares none is not checked: its index sets come from the document that uses it
(§9.7.10). -/
def rangeFaults (scope : Scope) (faq : Json) : List String :=
  if scope.indexSets.isEmpty || (entries faq "ranges").all (fun (symbol, _) =>
      match rangeSet faq symbol with | some set => scope.indexSets.contains set | none => true) then []
  else ["undefined_index_set"]

/-- The names an expression reads, and, for a name that an observed unknown of the
component defines to be just another name, that name too. -/
partial def aliasClosure (aliases : String → Option String) (names : List String) : List String :=
  names.foldl go []
where
  go (seen : List String) (name : String) : List String :=
    if seen.contains name then seen
    else match aliases name with
      | some next => go (name :: seen) next
      | none => name :: seen

/-- A loop symbol over a ragged index set is a position `1, 2, …`, not a member of the
set. So the body or the filter must read the set's `values` array
(`ragged_values_not_gathered`, §4.3.1), by its local name, by its full path, or through an
observed unknown defined as just that name. A value invention binds the member itself. -/
def raggedFaults (scope : Scope) (component : Component) (aliases : String → Option String)
    (faq : Json) : List String :=
  let ranges := entries faq "ranges"
  let canonical (name : String) := ((scope.find component name).map (·.qualified)).getD name
  let missing (symbol : String) : Bool := (do
    let set ← rangeSet faq symbol
    guard (scope.kindOf set == some "ragged")
    let values ← scope.indexSets[set]? >>= (get · "values") >>= string?
    let bound := (outputSymbols faq) ++ ranges.map Prod.fst
    let reads := aliasClosure aliases <| (["expr", "filter"].filterMap (get faq)).flatMap fun part =>
      (freeNames bound part).map canonical
    return !(reads.contains (canonical values) ||
      (!values.contains '.' && !component.declaresName values &&
        reads.any (·.endsWith ("." ++ values))))).getD false
  if inventsValues faq || !ranges.any (fun (symbol, _) => missing symbol) then []
  else ["ragged_values_not_gathered"]

/-! ## Join keys -/

/-- The `[left, right]` keys of a join clause. -/
def joinPairs (clause : Json) : List (List String) :=
  match get clause "on" with
  | some (.arr pairs) => pairs.map strings
  | _ => []

/-- The loop symbols that range over an index set. -/
def drawnBy (faq : Json) (set : String) : List String :=
  ((entries faq "ranges").map Prod.fst).filter fun symbol => rangeSet faq symbol == some set

/-- The index set a key names directly: that of a loop symbol, or an index set that some
range draws. -/
def directSet (faq : Json) (key : String) : Option String :=
  if ((entries faq "ranges").lookup key).isSome then rangeSet faq key
  else if (drawnBy faq key).isEmpty then none else some key

/-- A key read at a ragged or derived range has no one value for each position
(`join_key_kind`). -/
def keyKindFault (scope : Scope) (faq : Json) (key : String) : Bool :=
  match directSet faq key >>= scope.kindOf with
  | some kind => kind == "ragged" || kind == "derived"
  | none => false

/-- Keys are compared exactly, so a categorical set that a key ranges over must not have a
member that is `null` or a number that is not an integer (`join_key_invalid_type`,
CONFORMANCE_SPEC §5.5.1). -/
def keyTypeFault (scope : Scope) (faq : Json) (key : String) : Bool :=
  match rangeSet faq key >>= (scope.indexSets[·]?) with
  | some set => scope.kindOf ((rangeSet faq key).getD "") == some "categorical" &&
      match get set "members" with
      | some (.arr members) => members.any fun
          | .null | .num (.dec ..) => true
          | _ => false
      | _ => false
  | none => false

/-- Which range a key is read at must be clear (`join_side_ambiguous`). A key that is a
loop symbol says it. Two ranges over the index set of a data column are the two sides of
a self-join, in order. A key that names an index set which two or more ranges draw, and a
data column with three or more candidates, need `syms`. -/
def keyAmbiguous (scope : Scope) (component : Component) (faq : Json) (key : String) : Bool :=
  if ((entries faq "ranges").lookup key).isSome then false
  else if !(drawnBy faq key).isEmpty then (drawnBy faq key).length ≥ 2
  else match scope.find component key with
    | some column => match column.shape with
      | [set] => (drawnBy faq set).length ≥ 3
      | _ => false
    | none => false

/-- The faults of the join clauses of a `faq`. Each entry of `syms` must be a loop symbol
of the node (`join_syms_unknown_symbol`); a clause with `syms` is never ambiguous. -/
def joinFaults (scope : Scope) (component : Component) (faq : Json) : List String :=
  (items faq "join").flatMap fun (clause, _) =>
    let keys := (joinPairs clause).flatten
    let when_ (fault : Bool) (code : String) := if fault then [code] else []
    when_ (keys.any (keyTypeFault scope faq)) "join_key_invalid_type" ++
      when_ (keys.any (keyKindFault scope faq)) "join_key_kind" ++
      match field? clause "syms" with
      | some symbols => when_ ((strings symbols).any fun symbol =>
          ((entries faq "ranges").lookup symbol).isNone) "join_syms_unknown_symbol"
      | none => when_ (keys.any (keyAmbiguous scope component faq)) "join_side_ambiguous"

/-- A value invention over truth values must not read a value that the solver integrates or
solves for (`relational_node_in_continuous`, CONFORMANCE_SPEC §5.7.6): the values found
would change at every step. `solved` says which names are such. -/
def continuousFault (solved : String → Bool) (faq : Json) : List String :=
  let bound := outputSymbols faq ++ (entries faq "ranges").map Prod.fst
  if (match get faq "distinct" with | some (.bool true) => true | _ => false) &&
      (get faq "semiring" >>= string?) == some "bool_and_or" &&
      (["key", "expr"].filterMap (get faq)).any fun part => (freeNames bound part).any solved then
    ["relational_node_in_continuous"]
  else []

/-! ## The operator of a `broadcast` -/

/-- The `fn` of a `broadcast` is a scalar operator that takes its number of operands
(`Esm.Expr.broadcastArity`). -/
def broadcastFaults (node : Json) : List String :=
  match get node "fn" >>= string? with
  | some fn => if Esm.Expr.broadcastArity fn ((arguments node).getD []).length then []
    else ["invalid_broadcast_fn"]
  | none => ["invalid_broadcast_fn"]

/-- Every place in an expression whose node satisfies a test. -/
partial def placesOf (test : Json → Bool) (expr : Json) : List (List String) :=
  (if test expr then [[]] else []) ++ match expr with
    | .arr values => values.zipIdx.flatMap fun (value, index) =>
        (placesOf test value).map (toString index :: ·)
    | .obj fields => fields.flatMap fun (key, value) => (placesOf test value).map (key :: ·)
    | _ => []

/-- A scalar operator takes the numbers of operands of `Esm.Expr.broadcastArity`
(`operator_arity`, §4.2), at the node. -/
def arityFindings (site : Site) : List Finding :=
  (placesOf wrong site.expr).map fun place => ⟨"operator_arity", site.path ++ place, [], []⟩
where
  wrong (node : Json) : Bool := match opName node, arguments node with
    | some op, some args => [1, 2, 3].any (Esm.Expr.broadcastArity op) &&
        !args.isEmpty && !Esm.Expr.broadcastArity op args.length
    | _, _ => false

/-- The argument of an `ic` is the name of an unknown, or `D` of one
(`ic_invalid_argument`, §4.2). -/
def initialFindings (scope : Scope) (site : Site) : List Finding :=
  (placesOf wrong site.expr).map fun place => ⟨"ic_invalid_argument", site.path ++ place, [], []⟩
where
  wrong (node : Json) : Bool :=
    opName node == some "ic" && !((arguments node).any fun
      | [.str name] => unknown name
      | [inner] => opName inner == some "D" && (arguments inner).any fun
        | [.str name] => unknown name
        | _ => false
      | _ => false)
  unknown (name : String) : Bool :=
    !((scope.find site.component name).any Declared.isParameter)

/-- The faults of the nodes of one expression. -/
def nodeFindings (scope : Scope) (aliases : String → Option String) (solved : String → Bool)
    (site : Site) : List Finding :=
  let codes := (nodesOf "faq" site.expr).flatMap (fun faq =>
      outputFaults faq ++ rangeFaults scope faq ++ raggedFaults scope site.component aliases faq ++
        joinFaults scope site.component faq ++ continuousFault solved faq) ++
    (nodesOf "broadcast" site.expr).flatMap broadcastFaults
  codes.eraseDups.map fun code => ⟨code, site.path, [], []⟩

/-! ## The axes of the operator placeholder -/

/-- The `shape` of a model's `placeholder` (§6.4) names declared index sets. -/
def placeholderFindings (scope : Scope) (component : Component) : List Finding :=
  let axes := shapeOf ((get component.node "placeholder").getD .null)
  match axes.filter (!scope.indexSets.contains ·) with
  | missing :: _ => if scope.indexSets.isEmpty then []
      else [⟨"undefined_index_set", component.at ["placeholder", "shape"], [("name", .str missing)], []⟩]
  | [] => []

end Esm.Validity
