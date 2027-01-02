import Esm.Document.Render
import Esm.Rewrite.Applications
import Esm.Flatten.Namespacing
import Esm.Flattening.Tendencies

/-! The names an expression reads, and how flattening rewrites them (esm-libraries-spec §4.7.5 step 2). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

def invalid (detail : String) : Failure := ⟨"invalid_document", detail⟩
def unsupported (detail : String) : Failure := ⟨"unsupported_construct", detail⟩

def readEntries (node : Json) (key : String) : Except Failure Entries :=
  match get node key with
  | none => .ok []
  | some (.obj fields) => .ok fields
  | _ => .error (invalid s!"{key} must be an object")

def readList (node : Json) (key : String) : Except Failure (List Json) :=
  match get node key with
  | none => .ok []
  | some (.arr values) => .ok values
  | _ => .error (invalid s!"{key} must be an array")

def hasContent (node : Json) (key : String) : Bool :=
  match get node key with
  | none | some .null | some (.arr []) | some (.obj []) => false
  | _ => true

def withField (f : Json → Except Failure Json) (node : Json) (key : String) :
    Except Failure Json := do
  match get node key with
  | none | some .null => pure node
  | some value => return set node key (← f value)

abbrev scopedName := Esm.Flatten.scopedName

partial def mentionsOp (name : String) : Json → Bool
  | .arr values => values.any (mentionsOp name)
  | node@(.obj fields) =>
    (get node "op" >>= string?) == some name || fields.any fun (_, value) => mentionsOp name value
  | _ => false

/-- How the names of an expression are rewritten: a reference under the loop
symbols its enclosing nodes bind, and a join name under the symbols its own node
binds (the adapter's `Esm.Flatten.Resolver`). -/
structure NameMap where
  ref : List String → String → Except Failure Json
  key : List String → String → Except Failure Json

/-- Replace the names `lookup` gives an expression. A loop symbol is not a name of
the system, so it stays (§4.3). -/
def NameMap.replacing (lookup : String → Option Json) : NameMap where
  ref bound name :=
    pure (if Esm.Flatten.isLoop bound name then .str name else (lookup name).getD (.str name))
  key own name :=
    if Esm.Flatten.isLoop own name then pure (.str name)
    else match lookup name with
      | none => pure (.str name)
      | some (.str renamed) => pure (.str renamed)
      | some _ => .error (unsupported s!"join name {name} replaced by an expression")

/-- `Esm.Flatten.qualifier` over the hash indexes of the document's names
(`Esm.Flatten.Registry.ofSets_eq`), with the refusals outside the namespacing
model. `owner` is the path of the reading component. `_var` is left for operator_compose to expand. -/
def qualify (names : Esm.Flatten.Registry) (owner : List String) : NameMap :=
  let refuse (name : String) : Failure :=
    ⟨Esm.Flatten.unresolvedCode name, s!"{Esm.Scoping.dotted owner}: {name}"⟩
  let read (resolved : Option String) (name : String) : Except Failure Json :=
    match resolved with
    | some flat => .ok (.str flat)
    | none => .error (refuse name)
  { ref := fun bound name =>
      if name == "_var" && !bound.contains name then .ok (.str name)
      else read (Esm.Flatten.qualifyRef names owner bound name) name
    key := fun own name =>
      if name == "_var" && !own.contains name then .ok (.str name)
      else read (Esm.Flatten.qualifyKey names owner own name) name }

/-- A coupling factor as the description of an applied entry spells it, as a float. -/
def renderFactor (factor : Json) : String :=
  match factor with
  | .num (.int z) => s!"{z}.0"
  | other => Esm.Document.render other

def opName (node : Json) : Option String := get node "op" >>= string?

def arguments (node : Json) : Option (List Json) :=
  match get node "args" with
  | some (.arr args) => some args
  | _ => none

def op (name : String) (args : List Json) : Json :=
  .obj [("op", .str name), ("args", .arr args)]

inductive ExprContext where
  | value | equation | update | initialization
  /-- An equation's left-hand side, down to the element it writes. -/
  | target
  deriving BEq

/-- The fields of a node that hold one expression, and those that hold a list. -/
def expressionFields : List String := ["expr", "filter", "key", "lower", "upper"]
def expressionLists : List String := ["args", "values"]

/-- A named coupling can replace a read with a scaled variable. Its constant
factor remains outside the pre-update read. -/
partial def preValue (node : Json) : Json → Json
  | name@(.str _) => set node "args" (.arr [name])
  | value => match arguments value with
    | some args => set value "args" (.arr (args.map (preValue node)))
    | none => value

/-- Every loop symbol bound in a tree. -/
partial def loopsIn : Json → List String
  | .arr items => items.flatMap loopsIn
  | .obj fields => Esm.Rewrite.loopNames fields ++ fields.flatMap (loopsIn ·.2)
  | _ => []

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

/-- `names` read as loop symbols where the document declares no such variable. -/
def NameMap.orLoops (f : NameMap) (names : List String) : NameMap :=
  if names.isEmpty then f else { f with
    ref := fun bound name => match f.ref bound name with
      | .error failure => if names.contains name then .ok (.str name) else .error failure
      | ok => ok }

/-- Join names (CONFORMANCE §5.5.6): both sides of an `on` pair and the envelope
factors of an `overlap` gate. -/
def mapJoin (f : NameMap) (own : List String) (clause : Json) : Except Failure Json := do
  let name : Json → Except Failure Json
    | .str name => f.key own name
    | _ => throw (invalid "a join names its columns")
  let names (value : Json) : Except Failure Json := match value with
    | .arr items => .arr <$> items.mapM name
    | _ => throw (invalid "a join names its columns in a list")
  let clause ← withField (fun
    | .arr pairs => .arr <$> pairs.mapM names
    | _ => throw (invalid "a join's on must be a list of pairs")) clause "on"
  withField (fun gate => do withField names (← withField names gate "src_env") "tgt_env") clause "overlap"

/-- Map every name an expression reads, in its scope. A node's loop symbols
(`loopNames`) are in scope in all its child expressions (§4.3). An operator that
nothing lowered, such as `grad`, is kept: a system that holds one still flattens,
and is refused where it is built (esm-libraries-spec §4.7.6). Its other
fields (`output_idx`, the `ranges` keys and index-set names, shapes, axis names,
the operator's own name) name loop symbols, index sets or nothing the system
declares, and are copied. -/
partial def mapExpr (f : NameMap) (context : ExprContext) (tree : Json)
    (bound : List String := []) : Except Failure Json := do
  match tree with
  | .str name => f.ref bound name
  | .num _ | .bool _ => pure tree
  | .obj fields => do
    let some name := opName tree | throw (invalid "expression has no op")
    let some args := arguments tree | throw (invalid s!"{name} requires an args array")
    if name == "const" then
      unless args.isEmpty && (get tree "value").isSome do throw (invalid "const requires a value and no args")
      return tree
    -- §11.4.3: an initialization equation may read a starting value anywhere.
    if name == "ic" && context == .initialization then
      let [.str target] := args | throw (unsupported "ic requires a scalar variable")
      let .str renamed ← f.ref bound target | throw (invalid s!"ic target {target} is not a variable")
      return set tree "args" (.arr [.str renamed])
    if ["ic", "enum", "apply_operator"].contains name then
      throw (unsupported s!"{name} in a value position")
    if name == "Pre" then
      unless context == .update do throw (unsupported "Pre outside a parameter update")
      let [.str operand] := args | throw (invalid "Pre requires a scalar variable")
      return preValue tree (← f.ref bound operand)
    if name == "D" then
      unless args.length == 1 do throw ⟨"operator_arity", "D requires one operand"⟩
    let own := Esm.Rewrite.loopNames fields
    let inner := own ++ bound
    let f := if name == "makearray" then f.orLoops (operatorLoops (regionRank tree) (.obj fields)) else f
    let item (key : String) (value : Json) : Except Failure Json := do
      -- Below the `faq` and `D` of a left-hand side, everything is a value.
      let context := if context != .target || (name == "faq" && key == "expr") || (name == "D" && opName value == some "index")
        then context else .value
      mapExpr f context value inner
    let mapped ← fields.mapM fun (key, value) => do
      if let .null := value then return (key, value)
      if expressionFields.contains key then return (key, ← item key value)
      if expressionLists.contains key then
        let .arr items := value | throw (invalid s!"{name}: {key} must be an array")
        return (key, .arr (← items.mapM (item key)))
      if key == "ranges" then
        let .obj ranges := value | throw (invalid s!"{name}: ranges must be an object")
        return (key, .obj (← ranges.mapM fun (symbol, range) => match range with
          | .arr bounds => return (symbol, .arr (← bounds.mapM (item key)))
          | _ => return (symbol, range)))
      if key == "join" then
        let .arr clauses := value | throw (invalid s!"{name}: join must be an array")
        return (key, .arr (← clauses.mapM (mapJoin f own)))
      -- An application's arguments are read at its site, and may be written over
      -- its body's loop symbols (§4.2, `argmin`).
      if key == Esm.Rewrite.applicationField then
        let .obj roles := value | throw (invalid s!"{name}: {key} must be an object")
        let bound := loopsIn (.obj (fields.filter (·.1 != key))) ++ bound
        return (key, .obj (← roles.mapM fun (role, arguments) => do
          let .arr items := arguments | throw (invalid s!"{name}: {role} must be an array")
          return (role, .arr (← items.mapM (mapExpr f context · bound)))))
      return (key, value)
    return .obj mapped
  | _ => throw (unsupported "non-scalar expression")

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
      if Tendencies.isTimeDerivative lhs then writtenVariable operand true else none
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

def mapEquationSide (f : NameMap) (isLhs : Bool) (expr : Json) (bound : List String := []) :
    Except Failure Json := do
  if opName expr == some "ic" || (isLhs && opName expr == some "D") then
    let head := (opName expr).getD ""
    if head == "D" && ((get expr "wrt" >>= string?).getD "t") != "t" then
      throw (unsupported "spatial derivative on the left hand side")
    if let some name := scalarTarget expr head then
      let .str renamed ← f.ref [] name | throw (invalid s!"{head} target {name} is not a variable")
      return set expr "args" (.arr [.str renamed])
    unless head == "D" && writesElements expr do throw (unsupported s!"{head} requires a variable")
  if isLhs && opName expr == some "index" then
    -- §6.3.1, the bare-index definition: `bound` holds the symbols of the
    -- right-hand side, which the subscripts read and the variable does not.
    let some (operand :: subscripts) := arguments expr | throw (invalid "index requires an operand")
    let operand ← mapExpr f .target operand
    return set expr "args" (.arr (operand :: (← subscripts.mapM (mapExpr f .value · bound))))
  if isLhs then mapExpr f .target expr else
    -- The lift's loop goes around the whole right-hand side, so a stencil's loop
    -- symbol is one outside the stencil too (§4.3.2).
    mapExpr (f.orLoops (stencilLoops expr)) .equation expr bound

/-- The expressions a node holds, in every field that has one. -/
def children (fields : Entries) : List Json :=
  fields.flatMap fun (key, value) =>
    if expressionFields.contains key then [value]
    else if expressionLists.contains key then
      match value with | .arr items => items | _ => []
    else if key == "ranges" then
      match value with
      | .obj ranges => ranges.flatMap fun (_, range) => match range with | .arr bounds => bounds | _ => []
      | _ => []
    else []

/-- The names a node's `join` clauses hold, both sides of each `on` pair and each
envelope factor of an `overlap` gate. -/
def joinNames (fields : Entries) : List String :=
  match fields.lookup "join" with
  | some (.arr clauses) => clauses.flatMap fun clause =>
      let pairs := match get clause "on" with
        | some (.arr pairs) => pairs.flatMap Esm.Rewrite.Imports.strings
        | _ => []
      let gate := (get clause "overlap").getD .null
      pairs ++ ["src_env", "tgt_env"].flatMap fun side =>
        ((get gate side).map Esm.Rewrite.Imports.strings).getD []
  | _ => []

private theorem child_smaller {fields : Entries} {child : Json} (member : child ∈ children fields) :
    sizeOf child < sizeOf (Json.obj fields) := by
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
  · cases inValue

/-- The names of the system an expression reads under the loop symbols `bound`:
its free references and its nodes' join names. -/
def referenceNames (bound : List String) : Json → List String
  | .str name => if Esm.Flatten.isLoop bound name then [] else [name]
  | .obj fields =>
    let own := Esm.Rewrite.loopNames fields
    (joinNames fields).filter (!Esm.Flatten.isLoop own ·) ++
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
  | ref {bound : List String} : Esm.Flatten.isLoop bound name = false → Occurs name bound (.str name)
  | join {bound : List String} {fields : Entries} :
      name ∈ joinNames fields → Esm.Flatten.isLoop (Esm.Rewrite.loopNames fields) name = false →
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

def references (name : String) (expr : Json) : Bool := (referenceNames [] expr).contains name

def rewriteExprField (f : NameMap) (node : Json) (key : String)
    (context : ExprContext := .value) : Except Failure Json :=
  withField (mapExpr f context) node key

def replaceNames (replacements : Entries) : NameMap := .replacing fun name => replacements.lookup name

end Esm.Flattening
