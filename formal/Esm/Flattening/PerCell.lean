import Esm.Document.Notation
import Esm.Flattening.Cells
import Esm.Flattening.Equations

/-! Equations evaluated independently in every cell of added axes (esm-spec §4.7
"Lifting a mounted component over index sets", items 1 to 3, and §6.4 "Axes of
`_var`"). A component written over its own axes is read at one cell of the added
axes: every array of the component has those axes too, and each equation is ranged
over them by one `faq`.

The flattened system holds the lifted equations written out, so a construct that
only an evaluation per cell accepts is refused with `lift_over_unsupported`. -/

namespace Esm.Flattening.PerCell

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

def refused (detail : String) : Failure := ⟨"lift_over_unsupported", detail⟩

/-- How a name is read by the equations of the component. -/
inductive Reading where
  /-- A name with no axes: the same value in every cell. -/
  | scalar
  /-- An array of the component. `stored` are all its axes in order, the added ones
  included, and `own` those the component knows of, in the order it writes
  subscripts. -/
  | array (stored own : List String)
  /-- A variable that is not evaluated in every one of the added axes: read at the cell of
  the axes `at_`, which it has too, and on its own axes `own` after them. -/
  | outside (at_ own : List String)
  | refused (reason : String)

/-- The added axes and what the equations read. -/
structure Frame where
  /-- Each added axis with the loop symbol that stands for the cell. -/
  cell : List (String × Json)
  reading : String → Reading
  /-- The own axes of every name, for the shape of an expression. -/
  shapes : Shapes.System
  /-- A bare name of an `outside` array is read by index-set name. A component's own
  rewrite does not have the declarations of the others, so it refuses one. -/
  outsideByName : Bool
  /-- The start of a fresh loop symbol. -/
  stem : String
  /-- The number of subscripts a gather of `_var` has when it has fewer than `_var` has
  axes: the declared ones (esm-spec §6.4). The result's own loops, `loops`, give the rest. -/
  gathers : Option Nat := none
  loops : List (String × Json) := []

def Frame.symbol (frame : Frame) (i : Nat) : String := s!"{frame.stem}{i}"

/-- The own axes of an expression, or none when they cannot be told. -/
def Frame.axes (frame : Frame) (bound : List String) (tree : Json) : Option (List String) :=
  ((Shapes.axes frame.shapes bound tree).run {}).1

/-- The subscript of each axis of `stored`, taken from `positions` by index-set name.
An axis that occurs twice takes two positions in turn. -/
def subscripts? (stored : List String) (positions : List (String × Json)) : Option (List Json) :=
  match stored with
  | [] => some []
  | axis :: rest => do
    let subscript ← positions.lookup axis
    let i := positions.findIdx (·.1 == axis)
    return subscript :: (← subscripts? rest (positions.eraseIdx i))

def element (array : Json) (subscripts : List Json) : Json :=
  if subscripts.isEmpty then array else .obj [("op", .str "index"), ("args", .arr (array :: subscripts))]

private def gatherSubscripts (name : String) (stored : List String) (positions : List (String × Json)) :
    Except Failure (List Json) :=
  match subscripts? stored positions with
  | some subscripts => .ok subscripts
  | none => .error ⟨"array_shape_mismatch", s!"{name} on {stored} is read on {positions.map Prod.fst}"⟩

private def gather (name : String) (stored : List String) (positions : List (String × Json)) :
    Except Failure Json :=
  element (.str name) <$> gatherSubscripts name stored positions

/-- The loops of the cell for some of the added axes. -/
private def atCellOf (frame : Frame) (axes : List String) : Except Failure (List Json) :=
  gatherSubscripts "the cell" axes frame.cell

/-- `faq` with the given output loops, one per axis. -/
def over (loops axes : List String) (body : Json) : Json :=
  if loops.isEmpty then body else
    .obj [("op", .str "faq"), ("args", .arr []), ("output_idx", .arr (loops.map .str)), ("expr", body),
      ("ranges", .obj ((loops.zip axes).map fun (loop, axis) => (loop, .obj [("from", .str axis)])))]

private def outputs (tree : Json) : List String :=
  if opName tree == some "faq" then ((get tree "output_idx").map Esm.Rewrite.Imports.strings).getD [] else []

/-- The axes of the array a `faq` makes. A literal output index counts as one. -/
private def outputRank (tree : Json) : Nat :=
  match get tree "output_idx" with | some (.arr outputs) => outputs.length | _ => 0

/-- Whether an expression reads an array. -/
private def readsArray (frame : Frame) (tree : Json) : Bool :=
  (referenceNames [] tree).any fun name => match frame.reading name with
    | .scalar => false
    | _ => true

/-- The number of axes of a region, and of those on which it has more than one element. -/
def regionAxes (region : Json) : Nat × Nat :=
  let bounds := match region with | .arr bounds => bounds | _ => []
  let wide := bounds.filter fun bound => match bound with
    | .arr [start, stop] => !Esm.Rewrite.sameValue start stop
    | _ => true
  (bounds.length, wide.length)

/-- esm-spec §4.3.2: a region value that is an array of the given rank covers the
region's axes in order, or its axes of more than one element. -/
def placed (region : Json) (rank : Nat) : Bool :=
  rank == (regionAxes region).1 || rank == (regionAxes region).2

/-- The number of axes of a region value, or none when it cannot be told. -/
def regionValueRank (frame : Frame) (bound : List String) (item : Json) : Option Nat :=
  match opName item with
  | some "faq" => some (outputRank item)
  | some "makearray" => some (regionRank item)
  | some "const" => (get item "value").map fun constant => (Cells.literalExtents constant).length
  | _ => (frame.axes bound item).map List.length

/-- Whether a region value without axes stands for more than one element. A number does not
need to be read at the cell, and a region with no element has no value. -/
def spreadsScalar (frame : Frame) (region item : Json) : Bool :=
  let bounds := match region with | .arr bounds => bounds | _ => []
  let isEmpty := bounds.any fun bound => match bound with
    | .arr [.num (.int start), .num (.int stop)] => stop < start
    | _ => false
  let isNumber := match item with | .num _ => true | _ => false
  regionValueRank frame [] item == some 0 && (regionAxes region).2 != 0 && !isEmpty && !isNumber

/-- The regions of a `makearray` with their values. -/
def regionValues (tree : Json) : List (Json × Json) :=
  match get tree "regions", get tree "values" with
  | some (.arr regions), some (.arr values) => regions.zip values
  | _, _ => []

mutual

/-- The value of `tree` at the cell and at one element of its own axes. `positions`
gives the subscript for each axis, the added ones first. `depth` numbers the fresh
loop symbols. -/
partial def value (frame : Frame) (positions : List (String × Json)) (depth : Nat) (bound : List String)
    (tree : Json) : Except Failure Json := do
  let own := positions.drop frame.cell.length
  match tree with
  | .str name =>
    if Esm.Flatten.isLoop bound name then return tree
    match frame.reading name with
    | .scalar => return tree
    | .array stored _ => gather name stored positions
    | .outside at_ axes =>
      unless axes.isEmpty || frame.outsideByName do
        throw (refused s!"{name}, an array of a component that is not lifted, is read by its bare name")
      return element tree ((← atCellOf frame at_) ++ (← gatherSubscripts name axes positions))
    | .refused reason => throw (refused reason)
  | .obj fields =>
    let some op := opName tree | throw (invalid "expression has no op")
    let args := (arguments tree).getD []
    let inner := Esm.Rewrite.loopNames fields ++ bound
    if op == "const" then
      if let some (.arr _) := get tree "value" then
        throw (refused "an array constant in a value position names no index sets")
      return tree
    if op == "index" then
      let operand :: subscripts := args | throw (invalid "index requires an operand")
      let subscripts ← subscripts.mapM (value frame positions depth inner)
      return ← elementOf frame depth inner operand subscripts
    if op == "faq" then
      if outputRank tree == 0 then return ← reread frame positions depth bound tree
      let array ← atCell frame depth bound tree
      match frame.axes bound tree with
      | some axes => match subscripts? axes own with
        | some subscripts => return element array subscripts
        | none => throw ⟨"array_shape_mismatch", s!"a faq on {axes} is read on {own.map Prod.fst}"⟩
      | none =>
        unless own.length == outputRank tree do
          throw (refused "a faq whose axes cannot be matched with the result's")
        return element array (own.map Prod.snd)
    if op == "makearray" then
      unless own.length == regionRank tree do
        throw (refused "a nested makearray whose rank is not the result's")
      return element (← atCell frame depth bound tree) (own.map Prod.snd)
    if ["reshape", "transpose", "concat"].contains op then
      if readsArray frame tree then throw (refused s!"{op} of an array")
      return tree
    if op == "ic" || !Esm.Document.Notation.coreOpNames.contains op then
      if readsArray frame tree then throw (refused s!"{op} of an array")
      return tree
    return set tree "args" (.arr (← args.mapM (value frame positions depth inner)))
  | leaf => return leaf

/-- `index(operand, subscripts…)` at the cell, with the subscripts already read there. -/
partial def elementOf (frame : Frame) (depth : Nat) (bound : List String) (operand : Json)
    (subscripts : List Json) : Except Failure Json := do
  match operand with
  | .str name =>
    match frame.reading name with
    | .scalar => return element operand subscripts
    | .refused reason => throw (refused reason)
    | .array stored own =>
      if own.length == subscripts.length then
        gather name stored (frame.cell ++ own.zip subscripts)
      else if stored.length == subscripts.length then return element operand subscripts
      else if name == "_var" && frame.gathers == some subscripts.length then
        gather name stored (frame.cell ++ (own.take subscripts.length).zip subscripts ++ frame.loops)
      else throw ⟨"array_shape_mismatch", s!"{name} on {own} is read with {subscripts.length} subscripts"⟩
    | .outside at_ _ => return element operand ((← atCellOf frame at_) ++ subscripts)
  | _ =>
    if ["faq", "makearray", "const"].contains ((opName operand).getD "") then
      return element (← atCell frame depth bound operand) subscripts
    match frame.axes bound operand with
    | some axes =>
      unless axes.length == subscripts.length do
        throw ⟨"array_shape_mismatch", s!"an expression on {axes} is read with {subscripts.length} subscripts"⟩
      value frame (frame.cell ++ axes.zip subscripts) depth bound operand
    | none => throw (refused "an index of an expression whose axes cannot be told")

/-- `tree` as an array over its own axes, at the cell. -/
partial def atCell (frame : Frame) (depth : Nat) (bound : List String) (tree : Json) : Except Failure Json := do
  match opName tree with
  | some "const" => return tree
  | some "makearray" =>
    let values ← (regionValues tree).mapM fun (region, item) => do
      match regionValueRank frame bound item with
      | some 0 => value frame frame.cell depth bound item
      | some rank =>
        unless placed region rank do
          throw (refused s!"a region value with {rank} axes fits no placement in its region")
        atCell frame depth bound item
      | none => throw (refused "a region value whose axes cannot be told")
    return set tree "values" (.arr values)
  | op =>
    if op == some "faq" && outputRank tree != 0 then reread frame frame.cell depth bound tree
    else match frame.axes bound tree with
      | none => throw (refused "an array expression whose axes cannot be told")
      | some axes =>
        let loops := (List.range axes.length).map fun i => frame.symbol (depth + i)
        over loops axes <$> value frame (frame.cell ++ axes.zip (loops.map .str)) (depth + axes.length) bound tree

/-- A `faq` with its body, filter, key and bounds read at the cell. -/
partial def reread (frame : Frame) (positions : List (String × Json)) (depth : Nat) (bound : List String)
    (tree : Json) : Except Failure Json := do
  let .obj fields := tree | return tree
  let inner := Esm.Rewrite.loopNames fields ++ bound
  if (joinNames fields).any fun name => readsArray frame (.str name) && !Esm.Flatten.isLoop inner name then
    throw (refused "a join on an array of the component")
  return .obj (← fields.mapM fun (key, field) => do
    if expressionFields.contains key then return (key, ← value frame positions depth inner field)
    if key == "ranges" then
      if let .obj ranges := field then
        return (key, .obj (← ranges.mapM fun (symbol, range) => match range with
          | .arr bounds => return (symbol, .arr (← bounds.mapM (value frame positions depth inner)))
          | _ => return (symbol, range)))
    return (key, field))

end

/-- The order in which a result with the given own loops lists its loops: as the
array's axes lie in memory. -/
private def order (frame : Frame) (stored own : List String) (loops : List String) : List String :=
  let cell := frame.cell.filterMap fun (_, loop) => string? loop
  match subscripts? stored (frame.cell ++ own.zip (loops.map .str)) with
  | some subscripts => subscripts.filterMap string?
  | none => cell ++ loops

private def cellRanges (frame : Frame) : Entries :=
  frame.cell.filterMap fun (axis, loop) => (string? loop).map (·, .obj [("from", .str axis)])

/-- `rhs`, the whole value of an array on the given axes, over the added axes too. When it
is a `makearray`, a region value without axes is accepted only for a region of one
element (`spreadsScalar`). -/
def whole (frame : Frame) (stored own : List String) (rhs : Json) : Except Failure Json := do
  if opName rhs == some "makearray" then
    for (region, item) in regionValues rhs do
      if spreadsScalar frame region item then
        throw (refused "a scalar region value over a region of more than one element")
  let depth := frame.cell.length
  let symbols := if (outputs rhs).length == own.length then outputs rhs
    else (List.range own.length).map fun i => frame.symbol (depth + i)
  let frame := { frame with loops := own.zip (symbols.map .str) }
  if !own.isEmpty && (outputs rhs).length == own.length then
    let body ← reread frame frame.cell depth [] rhs
    let loops := order frame stored own (outputs rhs)
    return set (set body "output_idx" (.arr (loops.map .str)))
      "ranges" (.obj (cellRanges frame ++ entries body "ranges"))
  let loops := symbols
  let positions := frame.cell ++ own.zip (loops.map .str)
  let body ← value frame positions (depth + own.length) [] rhs
  let axis (loop : String) := (positions.find? fun (_, other) => string? other == some loop).map Prod.fst
  let loops := order frame stored own loops
  return over loops (loops.filterMap axis) body

/-- An equation for the derivative of every element of an array,
`faq{i}(D(index(x, i…)))`, as one for the whole array, `D(x)`. -/
private def wholeDerivative (equation : Equation) : Equation :=
  let whole : Option (Json × List String) := do
    let node ← get equation.lhs "expr"
    guard (opName equation.lhs == some "faq" && opName node == some "D")
    let [operand] ← arguments node | none
    let name :: subscripts ← arguments operand | none
    let loops := outputs equation.lhs
    guard (opName operand == some "index" && subscripts.filterMap string? == loops && subscripts.length == loops.length)
    return (set node "args" (.arr [name]), loops)
  match whole with
  | none => equation
  | some (derivative, loops) =>
    let array (term : Json) := if outputs term == loops then term else set equation.lhs "expr" term
    { equation with lhs := derivative }.withTerms
      (equation.contributions.map fun (term, origins) => (array term, origins))

/-- An equation over the added axes. `keepsWhole` leaves `D(x)` as it is, which then
defines the whole array `x`. Otherwise it takes the form of a pointwise lift, the
derivative of one element inside the `faq`. -/
def equation (frame : Frame) (keepsWhole : Bool) (equation : Equation) : Except Failure Equation := do
  let equation := wholeDerivative equation
  let arrayOf (name : String) : Except Failure (List String × List String) :=
    match frame.reading name with
    | .array stored own => .ok (stored, own)
    | .scalar => .ok ([], [])
    | _ => .error (refused s!"an equation for {name}, which is not evaluated per cell")
  let initial := scalarTarget equation.lhs "ic"
  if equation.mentionsIc && (initial.isNone || equation.contributions.any fun (term, _) => mentionsOp "ic" term) then
    throw (refused "an initialization equation that is not an explicit initial condition")
  let named := initial.orElse fun _ => (string? equation.lhs).orElse fun _ => scalarTarget equation.lhs "D"
  if let some name := named then
    let (stored, own) ← arrayOf name
    let terms ← equation.contributions.mapM fun (term, origins) =>
      return (← whole frame stored own term, origins)
    let lifted := equation.withTerms terms
    if keepsWhole || (scalarTarget equation.lhs "D").isNone then return lifted
    -- The loops of the right-hand side, or the cell's when it holds no array.
    let loops := ((terms.head?.map fun (term, _) => outputs term).getD [])
    let ranges := ((terms.head?.bind fun (term, _) => get term "ranges").getD (.obj []))
    let body := set equation.lhs "args" (.arr [element (.str name) (loops.map .str)])
    return { lifted with lhs := .obj [("op", .str "faq"), ("args", .arr []),
      ("output_idx", .arr (loops.map .str)), ("expr", body), ("ranges", ranges)] }
  -- An equation for elements: its loops are on the left-hand side.
  let some lhs := Cells.withOwnLoops equation.lhs equation.rhs
    | throw (refused "an equation whose left-hand side has no loops of its own")
  let some (name, _) := writtenVariable lhs
    | throw (refused "an equation whose left side is an expression")
  let (_, own) ← arrayOf name
  let loops := outputs lhs
  let node := if loops.isEmpty then lhs else (get lhs "expr").getD .null
  let atElement (node : Json) : Except Failure (Json × List Json) := do
    let some (operand :: subscripts) := arguments node | throw (invalid "index requires an operand")
    return (← elementOf frame frame.cell.length loops operand subscripts, subscripts)
  let (node, subscripts) ← match opName node, arguments node with
    | some "D", some [operand] => do
      let (operand, subscripts) ← atElement operand
      pure (set node "args" (.arr [operand]), subscripts)
    | _, _ => atElement node
  let cell := frame.cell.filterMap fun (_, loop) => string? loop
  let front := match arguments (if opName node == some "D" then (arguments node >>= List.head?).getD .null else node) with
    | some (_ :: first :: _) => cell.isEmpty || (string? first).any cell.contains
    | _ => true
  let all := if front then cell ++ loops else loops ++ cell
  let ranges := cellRanges frame ++ entries lhs "ranges"
  let ranged (body : Json) : Json := .obj [("op", .str "faq"), ("args", .arr []),
    ("output_idx", .arr (all.map .str)), ("expr", body), ("ranges", .obj ranges)]
  let terms ← equation.contributions.mapM fun (term, origins) => do
    if !loops.isEmpty && outputs term == loops then
      let body ← reread frame frame.cell frame.cell.length [] term
      return (set (set body "output_idx" (.arr (all.map .str))) "ranges"
        (.obj (cellRanges frame ++ entries body "ranges")), origins)
    let body ← value frame (frame.cell ++ own.zip subscripts) frame.cell.length loops term
    return (ranged body, origins)
  return { equation with lhs := ranged node }.withTerms terms

/-- An array default of a variable with a copy for each cell of the added axes. -/
def spread (frame : Frame) (size : String → Option Nat) : List String → Json → Except Failure Json
  | [], item => .ok item
  | axis :: rest, item =>
    if (frame.cell.lookup axis).isSome then do
      let some n := size axis
        | throw (refused s!"an array default over {axis}, whose size is not a known integer")
      return .arr (List.replicate n (← spread frame size rest item))
    else match item with
      | .arr items => .arr <$> items.mapM (spread frame size rest)
      | _ => spread frame size rest item

/-- A declaration with all the axes of `stored`. -/
def declaration (frame : Frame) (indexSets : Entries) (stored : List String) (var : Variable) :
    Except Failure Variable := do
  let size (axis : String) : Option Nat := match indexSets.lookup axis >>= (get · "size") with
    | some (.num (.int size)) => some size.toNat
    | _ => none
  for axis in frame.cell.map Prod.fst do
    unless (indexSets.lookup axis).isSome do throw ⟨"undefined_index_set", s!"{var.name}: {axis}"⟩
  let shaped := set var.declaration "shape" (.arr (stored.map .str))
  match get shaped "default" with
  | some (.arr items) => return { var with declaration := set shaped "default" (← spread frame size stored (.arr items)) }
  | _ => return { var with declaration := shaped }

/-- A stem no name or loop symbol of the expressions starts with. -/
partial def freshStem (expressions : List Json) : String :=
  let rec names : Json → List String
    | .str name => [name]
    | .arr items => items.flatMap names
    | .obj fields => fields.flatMap fun (key, field) => key :: names field
    | _ => []
  let taken := expressions.flatMap names
  let rec go (stem : String) : String := if taken.any (·.startsWith stem) then go ("_" ++ stem) else stem
  go "_p"

end Esm.Flattening.PerCell
