import Esm.Flatten.Namespacing
import Esm.Rewrite.Imports

/-! # The names an expression reads (esm-spec §4.3, §4.9)

One traversal of an expression's fields, shared by flattening and by validation:
which fields hold expressions, which names occur free in them, and which variable
a left-hand side defines. -/

namespace Esm.Scoping

open Esm.Document (Json)
open Esm.Flatten (isLoop)
open Esm.Rewrite.Imports (Entries entries get string? strings)

/-- Whether the component at `path` is the system `system` or a part of it. A
coupling entry may name a nested system by its dotted path (esm-spec §4.9.2). -/
def inSystem (system path : String) : Bool := path == system || path.startsWith (system ++ ".")

/-- Whether an operator `name` occurs anywhere in a tree. -/
partial def mentionsOp (name : String) : Json → Bool
  | .arr values => values.any (mentionsOp name)
  | node@(.obj fields) =>
    (get node "op" >>= string?) == some name || fields.any fun (_, value) => mentionsOp name value
  | _ => false

/-- The operator of an expression node. -/
def opName (node : Json) : Option String := get node "op" >>= string?

/-- The `args` of an expression node. -/
def arguments (node : Json) : Option (List Json) :=
  match get node "args" with
  | some (.arr args) => some args
  | _ => none

/-- A derivative with respect to time, which is what `D` means unless its `wrt`
names an axis (§4.2). -/
def isTimeDerivative (expr : Json) : Bool :=
  opName expr == some "D" && ((get expr "wrt" >>= string?).getD "t") == "t"

/-- The fields of a node that hold one expression. -/
def expressionFields : List String := ["expr", "filter", "key", "lower", "upper"]

/-- The fields of a node that hold a list of expressions. -/
def expressionLists : List String := ["args", "values"]

/-- The loop symbols an operator `makearray` leaves free for the pointwise lift
to bind (esm-libraries-spec §4.7.5): the subscripts of a gather, inside its
`values`, that has one bare name per dimension of its regions. -/
partial def operatorLoops (rank : Nat) : Json → List String
  | .arr items => items.flatMap (operatorLoops rank)
  | tree@(.obj fields) =>
    let own := match opName tree, arguments tree with
      | some "index", some (.str _ :: subscripts) =>
        let names := subscripts.filterMap string?
        if names.length == rank && subscripts.length == rank then names else []
      | _, _ => []
    own ++ fields.flatMap (operatorLoops rank ·.2)
  | _ => []

/-- The number of axes of a `makearray`'s regions. -/
def regionRank (makearray : Json) : Nat :=
  match get makearray "regions" with
  | some (.arr (.arr region :: _)) => region.length
  | _ => 0

/-- The free loop symbols of every operator `makearray` in a tree. -/
partial def stencilLoops : Json → List String
  | .arr items => items.flatMap stencilLoops
  | tree@(.obj fields) =>
    if opName tree == some "makearray" then operatorLoops (regionRank tree) tree
    else fields.flatMap (stencilLoops ·.2)
  | _ => []

/-- The variable `v` of a node that is exactly `head(v)`. -/
def scalarTarget (node : Json) (head : String) : Option String :=
  match opName node, arguments node with
  | some name, some [.str var] => if name == head then some var else none
  | _, _ => none

/-- The variable a left-hand side names, read through any `faq`, `D` and `index`
(§6.3.1, its base name), and whether a time derivative is on the way. An
expression left-hand side names none. -/
partial def writtenVariable (lhs : Json) (derivative : Bool := false) : Option (String × Bool) :=
  match lhs with
  | .str name => some (name, derivative)
  | _ => match opName lhs, arguments lhs with
    | some "D", some [operand] =>
      if isTimeDerivative lhs then writtenVariable operand true else none
    | some "index", some (operand :: _) =>
      -- An indexed expression is a value, not the variable it is computed from.
      match operand with
      | .str name => some (name, derivative)
      | _ => (scalarTarget operand "D").map (·, true)
    | some "faq", some _ => (get lhs "expr").bind (writtenVariable · derivative)
    | _, _ => none

/-- The variable whose derivative a left-hand side writes. -/
def derivativeTarget (lhs : Json) : Option String :=
  match writtenVariable lhs with
  | some (name, true) => some name
  | _ => none

/-- A left-hand side that names its variable without writing all of it. -/
def writesElements (lhs : Json) : Bool :=
  (writtenVariable lhs).isSome && (string? lhs).isNone && (scalarTarget lhs "D").isNone

/-- The conventional coordinate names of §4.9.1 clause (iii). -/
def conventionalCoordinates : List String := ["x", "y", "z", "lon", "lat", "lev"]

/-- Every name the document makes a coordinate (§4.9.1 clauses (i) and (ii)):
an `index_sets` key, or the value of a `dim` or `wrt` field anywhere. `t` and the
independent variable are time. -/
partial def axisNames : Json → List String
  | .obj fields => fields.flatMap fun (key, value) =>
      match key, value with
      | "dim", .str name | "wrt", .str name => [name]
      | _, value => axisNames value
  | .arr values => values.flatMap axisNames
  | _ => []

/-- The coordinate names of a document (`axisNames`), without the time names. -/
def documentCoordinates (document : Json) (time : String) : List String :=
  ((entries document "index_sets").map Prod.fst ++ axisNames document).filter
    fun name => name != time && name != "t"

/-- §4.3: the loop symbols of an indexed left-hand side, `faq{k}(index(V, k)) ~ …`,
are bound over the right-hand side too, whatever the component declares. -/
def frameSymbols : Json → List String
  | lhs@(.obj fields) => if opName lhs == some "faq" then Esm.Rewrite.loopNames fields else []
  | _ => []

/-- The expressions a node holds, in every field that has one. The operands of `enum` are
the names of an enumeration and of its member (§9.3), not expressions. -/
def children (fields : Entries) : List Json :=
  if opName (.obj fields) == some "enum" then [] else
  fields.flatMap fun (key, value) =>
    if expressionFields.contains key then [value]
    else if expressionLists.contains key then
      match value with | .arr items => items | _ => []
    else if key == "ranges" then
      match value with
      | .obj ranges => ranges.flatMap fun (_, range) => match range with | .arr bounds => bounds | _ => []
      | _ => []
    else if key == "bindings" then
      match value with | .obj arguments => arguments.map Prod.snd | _ => []
    else []

/-- The names a node's `join` clauses hold, both sides of each `on` pair and each
envelope factor of an `overlap` gate. -/
def joinNames (fields : Entries) : List String :=
  match fields.lookup "join" with
  | some (.arr clauses) => clauses.flatMap fun clause =>
      let pairs := match get clause "on" with
        | some (.arr pairs) => pairs.flatMap strings
        | _ => []
      let gate := (get clause "overlap").getD .null
      pairs ++ ["src_env", "tgt_env"].flatMap fun side =>
        ((get gate side).map strings).getD []
  | _ => []

private theorem child_smaller {fields : Entries} {child : Json} (member : child ∈ children fields) :
    sizeOf child < sizeOf (Json.obj fields) := by
  unfold children at member
  split at member
  · cases member
  obtain ⟨⟨key, value⟩, inFields, inValue⟩ := List.mem_flatMap.1 member
  have field := List.sizeOf_lt_of_mem inFields
  simp only [Json.obj.sizeOf_spec, Prod.mk.sizeOf_spec] at field ⊢
  simp only at inValue
  split at inValue
  · obtain rfl := List.mem_singleton.1 inValue
    omega
  split at inValue
  · split at inValue
    · have := List.sizeOf_lt_of_mem inValue
      simp only [Json.arr.sizeOf_spec] at field
      omega
    · cases inValue
  split at inValue
  · split at inValue
    · rename_i ranges
      obtain ⟨⟨symbol, range⟩, inRanges, inRange⟩ := List.mem_flatMap.1 inValue
      have entry := List.sizeOf_lt_of_mem inRanges
      simp only at inRange
      split at inRange
      · have := List.sizeOf_lt_of_mem inRange
        simp only [Json.obj.sizeOf_spec, Json.arr.sizeOf_spec, Prod.mk.sizeOf_spec] at field entry
        omega
      · cases inRange
    · cases inValue
  split at inValue
  · split at inValue
    · obtain ⟨⟨name, argument⟩, inArguments, rfl⟩ := List.mem_map.1 inValue
      have entry := List.sizeOf_lt_of_mem inArguments
      change sizeOf argument < _
      simp only [Json.obj.sizeOf_spec, Prod.mk.sizeOf_spec] at field entry
      omega
    · cases inValue
  · cases inValue

/-- The names of the system an expression reads under the loop symbols `bound`:
its free references and its nodes' join names. -/
def referenceNames (bound : List String) : Json → List String
  | .str name => if isLoop bound name then [] else [name]
  | .obj fields =>
    let own := Esm.Rewrite.loopNames fields
    (joinNames fields).filter (!isLoop own ·) ++
      (children fields).attach.flatMap fun child => referenceNames (own ++ bound) child.val
  | _ => []
termination_by expr => sizeOf expr
decreasing_by exact child_smaller child.property

/-- `name` occurs free in an expression read under the loop symbols `bound`: as a
reference no enclosing node binds (§4.3), reached through any field that holds
expressions, or as a join name its own node does not bind. Other fields,
including an operator's name, loop symbols and index-set names, hold no
reference. -/
inductive Occurs (name : String) : List String → Json → Prop where
  | ref {bound : List String} : isLoop bound name = false → Occurs name bound (.str name)
  | join {bound : List String} {fields : Entries} :
      name ∈ joinNames fields → isLoop (Esm.Rewrite.loopNames fields) name = false →
      Occurs name bound (.obj fields)
  | child {bound : List String} {fields : Entries} {child : Json} :
      child ∈ children fields → Occurs name (Esm.Rewrite.loopNames fields ++ bound) child →
      Occurs name bound (.obj fields)

theorem mem_referenceNames (name : String) (bound : List String) (expr : Json) :
    name ∈ referenceNames bound expr ↔ Occurs name bound expr := by
  cases expr with
  | str s =>
    rw [referenceNames]
    constructor
    · intro member
      split at member
      · cases member
      · obtain rfl := List.mem_singleton.1 member
        exact .ref (Bool.eq_false_iff.2 ‹¬ _›)
    · rintro ⟨free⟩
      simp [free]
  | obj fields =>
    rw [referenceNames]
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', List.mem_flatMap]
    constructor
    · rintro (⟨member, free⟩ | ⟨child, _, member⟩)
      · exact .join member free
      · have := child_smaller child.property
        exact .child child.property ((mem_referenceNames name _ child.val).mp member)
    · intro occurs
      cases occurs with
      | join member free => exact .inl ⟨member, free⟩
      | child inFields occurs =>
        have := child_smaller inFields
        exact .inr ⟨⟨_, inFields⟩, List.mem_attach _ _, (mem_referenceNames name _ _).mpr occurs⟩
  | _ => simp only [referenceNames, List.not_mem_nil, false_iff]; intro h; cases h
termination_by sizeOf expr
decreasing_by all_goals assumption

/-- Whether `name` occurs free in an expression, join names included. -/
def references (name : String) (expr : Json) : Bool := (referenceNames [] expr).contains name

/-- The names an expression reads as references, under the loop symbols `bound`.
The names of a `join` clause are not among them: a key may also name an index set
(§4.9.5). -/
def freeNames (bound : List String) : Json → List String
  | .str name => if isLoop bound name then [] else [name]
  | .obj fields =>
    (children fields).attach.flatMap fun child =>
      freeNames (Esm.Rewrite.loopNames fields ++ bound) child.val
  | _ => []
termination_by expr => sizeOf expr
decreasing_by exact child_smaller child.property

/-- `name` is read by an expression under the loop symbols `bound`: it is the
expression itself and no enclosing node binds it, or a child expression reads it. -/
inductive FreeIn (name : String) : List String → Json → Prop where
  | ref {bound : List String} : isLoop bound name = false → FreeIn name bound (.str name)
  | child {bound : List String} {fields : Entries} {child : Json} :
      child ∈ children fields → FreeIn name (Esm.Rewrite.loopNames fields ++ bound) child →
      FreeIn name bound (.obj fields)

theorem mem_freeNames (name : String) (bound : List String) (expr : Json) :
    name ∈ freeNames bound expr ↔ FreeIn name bound expr := by
  cases expr with
  | str s =>
    rw [freeNames]
    constructor
    · intro member
      split at member
      · cases member
      · obtain rfl := List.mem_singleton.1 member
        exact .ref (Bool.eq_false_iff.2 ‹¬ _›)
    · rintro ⟨free⟩
      simp [free]
  | obj fields =>
    rw [freeNames]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨child, _, member⟩
      have := child_smaller child.property
      exact .child child.property ((mem_freeNames name _ child.val).mp member)
    · intro occurs
      cases occurs with
      | child inFields occurs =>
        have := child_smaller inFields
        exact ⟨⟨_, inFields⟩, List.mem_attach _ _, (mem_freeNames name _ _).mpr occurs⟩
  | _ => simp only [freeNames, List.not_mem_nil, false_iff]; intro h; cases h
termination_by sizeOf expr
decreasing_by all_goals assumption

end Esm.Scoping
