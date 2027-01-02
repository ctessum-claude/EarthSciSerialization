import Esm.Validity.Declarations
import Esm.Validity.Faq

/-! # Whole arrays in expressions (esm-spec §4.3.1, §4.3.4)

These rules read a document with the calls of its defined operators as written: what such
a call does with an array is the definition's to say (§9.6.11). -/

namespace Esm.Validity

open Esm.Document (Json JNum)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (arguments children opName scalarTarget)

/-- Whether an operator applies element by element: it is a scalar operator, at some number
of operands (§4.3.4). -/
def isElementwiseOp (op : String) : Bool := [1, 2, 3].any (Esm.Expr.broadcastArity op)

#guard ["+", "min", "sin", "ifelse", "erf", "==", "not"].all isElementwiseOp
#guard !(["faq", "index", "makearray", "reshape", "D", "const", "Pre", "partial"].any isElementwiseOp)

/-- The operands that an expression combines element by element: itself, or those of its
elementwise operators. -/
partial def elementwiseOperands (expr : Json) : List Json :=
  match opName expr with
  | some op => if op == "broadcast" || isElementwiseOp op then
      ((arguments expr).getD []).flatMap elementwiseOperands
    else [expr]
  | none => [expr]

/-! ## A whole array inside a `faq` -/

/-- The plain names of arrays that the body or the filter of a `faq` uses element by
element. The body is evaluated once for each tuple of loop values, so a whole array there
does not say which loop each of its axes is: it must be read through `index`. -/
partial def bareArrays (isArray : String → Bool) (bound : List String) (expr : Json) : List String :=
  match expr with
  | .obj fields =>
    if opName expr == some "apply_operator" then [] else
    let inner := Esm.Rewrite.loopNames fields ++ bound
    let own := if opName expr == some "faq" then
        (["expr", "filter"].filterMap (get expr)).flatMap fun part =>
          (elementwiseOperands part).filterMap fun operand => do
            let name ← string? operand
            guard (!Esm.Flatten.isLoop inner name && isArray name)
            return name
      else []
    own ++ (children fields).flatMap (bareArrays isArray inner)
  | _ => []

/-- `faq_bare_array_operand`, at the right-hand side. An equation that defines a variable
without a derivative may name that variable: a bare read of itself is a cycle, which has
its own code. -/
def bareArrayFindings (scope : Scope) (equation : PlacedEquation) : List Finding :=
  let defined := if Esm.Scoping.mentionsOp "D" equation.lhs then none
    else (Esm.Scoping.writtenVariable equation.lhs).map Prod.fst
  let isArray (name : String) := defined != some name &&
    ((scope.find equation.component name).map fun declared => !declared.shape.isEmpty).getD false
  let frame := Esm.Scoping.frameSymbols equation.lhs
  -- A right-hand side that reads a loop of the left-hand `faq` is the body of that `faq`.
  let body := if (Esm.Scoping.freeNames [] equation.rhs).any frame.contains then
      (elementwiseOperands equation.rhs).filterMap fun operand => do
        let name ← string? operand
        guard (!Esm.Flatten.isLoop frame name && isArray name)
        return name
    else []
  let found := body ++ bareArrays isArray frame equation.rhs
  match found.head? with
  | some name => [⟨"faq_bare_array_operand", equation.path ++ ["rhs"], [("variable", .str name)],
      [scope.quote equation.component name]⟩]
  | none => []

/-! ## Operands against the result -/

/-- The axes of an operand. -/
inductive OperandAxes where
  /-- Index sets, aligned by name (§4.3.4, rule 1). -/
  | named (sets : List String)
  /-- Numbers of elements, aligned by position (§4.3.4, rule 2); `none` where one is not
  known at load. -/
  | positional (extents : List (Option Nat))

/-- The extents of nested arrays, when all branches agree. -/
partial def literalExtents : Json → Option (List Nat)
  | .arr [] => some [0]
  | .arr (first :: rest) => do
    let inner ← literalExtents first
    guard (rest.all fun value => literalExtents value == some inner)
    return (rest.length + 1) :: inner
  | _ => some []

private def natural? : Json → Option Int
  | .num (.int value) => some value
  | _ => none

/-- The number of values of an inline interval, `[start, stop]` or `[start, step, stop]`. -/
def intervalExtent (bounds : List Json) : Option Nat := do
  match ← bounds.mapM natural? with
  | [start, stop] => some (stop - start + 1).toNat
  | [start, step, stop] => if step == 0 then none else some ((stop - start) / step + 1).toNat
  | _ => none

/-- The axes of one output index of a `faq`: an index set, or a number of elements. -/
def outputAxis (extent : String → Option Nat) (faq output : Json) : Option String × Option Nat :=
  match output with
  | .str symbol => match rangeSet faq symbol, (entries faq "ranges").lookup symbol with
    | some set, some range => (some set, if (get range "of").isSome then none else extent set)
    | _, some (.arr bounds) => (none, intervalExtent bounds)
    | _, _ => (none, none)
  -- The output index `1` is an axis of one element.
  | _ => (none, some 1)

/-- The last position that the regions of a `makearray` write, on each axis. A region that
is empty on some axis writes nothing (§4.3.2). -/
def makearrayExtents (node : Json) : List (Option Nat) :=
  let isEmpty (region : Json) : Bool := match region with
    | .arr axes => axes.any fun
      | .arr [start, stop] => match natural? start, natural? stop with
        | some start, some stop => stop < start
        | _, _ => false
      | _ => false
    | _ => false
  let regions := (items node "regions").map fun (region, _) => (match region with
    | .arr axes => axes.map fun
      | .arr [_, stop] => natural? stop
      | _ => none
    | _ => [], isEmpty region)
  let rank := ((regions.headD ([], false)).1).length
  let regions := (regions.filter (!·.2)).map Prod.fst
  (List.range rank).map fun axis =>
    ((regions.mapM fun region => (region[axis]?).join).map fun stops => (stops.foldl max 0).toNat)

/-- The axes of an operand that is an array, when the document fixes them. A name that is
declared with no shape, a call of a defined operator and a gather with array subscripts
are left to the build. -/
def operandAxes (scope : Scope) (extent : String → Option Nat) (component : Component)
    (operand : Json) : Option OperandAxes :=
  match operand with
  | .str name => do
    let declared ← scope.find component name
    guard !declared.shape.isEmpty
    return .named declared.shape
  | _ => match opName operand with
    | some "faq" =>
      match get operand "output_idx" with
      | some (.arr outputs) =>
        if outputs.isEmpty || inventsValues operand || !(outputSymbols operand).Nodup then none
        else
          let axes := outputs.map (outputAxis extent operand)
          match axes.mapM Prod.fst with
          | some sets => if sets.Nodup then some (.named sets) else some (.positional (axes.map Prod.snd))
          | none => some (.positional (axes.map Prod.snd))
      | _ => none
    | some "const" => match (get operand "value") >>= literalExtents with
      | some (first :: rest) => some (.positional ((first :: rest).map some))
      | _ => none
    | some "makearray" => some (.positional (makearrayExtents operand))
    | some "reshape" => match get operand "shape" with
      | some (.arr sizes) => some (.positional (sizes.map fun size => (natural? size).map Int.toNat))
      | _ => none
    | _ => none

/-- Whether an operand fits a result with the axes `result`. Named axes must be among
those of the result, in any order. Positional axes match from the first: each has the
result's extent or one element, and there are not more of them than the result has. -/
def OperandAxes.fits (extent : String → Option Nat) (result : List String) : OperandAxes → Bool
  | .named sets => sets.all result.contains
  | .positional extents => extents.length ≤ result.length &&
      (extents.zip result).all fun (given, axis) => match given, extent axis with
        | some given, some wanted => given == 1 || given == wanted
        | _, _ => true

/-- Whether an array that is a whole initial value sets only cells that the variable has. It
may leave some out (§11.4.3): placed by position, it has all the variable's axes, at most
its extent on each, and the interval of an output index lies inside that extent. -/
def startsInside (extent : String → Option Nat) (shape : List String) (operand : Json)
    (axes : OperandAxes) : Bool :=
  match axes with
  | .named _ => axes.fits extent shape
  | .positional extents =>
    let bounds (position : Nat) : Option (List Int) := do
      let .arr outputs ← get operand "output_idx" | none
      let .arr bounds ← (entries operand "ranges").lookup (← string? (← outputs[position]?)) | none
      bounds.mapM natural?
    extents.length == shape.length && (extents.zip shape).zipIdx.all fun ((given, axis), position) =>
      match given, extent axis with
      | some given, some size => given == 0 || match bounds position with
        | some values => 1 ≤ values.headD 1 && values.getLastD 1 ≤ size
        | none => given ≤ size
      | _, _ => true

/-- `array_shape_mismatch` (§4.3.4), for an equation that defines a whole shaped variable,
its derivative or its initial value (§11.4.3): every operand of the right-hand side fits the declared shape. A
subscripted left-hand side is checked by the build, which knows the cells it writes. The
equations of an operator model are checked once it has its state's axes (§6.4). -/
def alignmentFindings (scope : Scope) (extent : String → Option Nat) (equation : PlacedEquation) :
    List Finding :=
  let whole := (string? equation.lhs).orElse fun _ =>
    (scalarTarget equation.lhs "D").orElse fun _ => scalarTarget equation.lhs "ic"
  match whole.bind fun name => (scope.find equation.component name).map fun found => (name, found) with
  | none => []
  | some (name, target) =>
    if target.shape.isEmpty || equation.component.isOperator then [] else
    let initial := opName equation.lhs == some "ic" && (elementwiseOperands equation.rhs).length == 1 &&
      (opName equation.rhs).any fun op => op != "broadcast" && !isElementwiseOp op
    let wrong := (elementwiseOperands equation.rhs).find? fun operand =>
      match operandAxes scope extent equation.component operand with
      | some axes =>
        if initial then !startsInside extent target.shape operand axes else !axes.fits extent target.shape
      | none => false
    match wrong with
    | none => []
    | some operand =>
      let other := (string? operand).map (scope.quote equation.component)
      [⟨"array_shape_mismatch", equation.path ++ ["rhs"], [("variable", .str name)],
        scope.quote equation.component name :: other.toList⟩]

end Esm.Validity
