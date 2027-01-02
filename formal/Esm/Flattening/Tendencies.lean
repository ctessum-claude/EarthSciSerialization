import Esm.Document.Render
import Esm.Rewrite.Imports

/-! Resolve structural time derivatives after coupling (esm-spec §4.2). -/

namespace Esm.Flattening.Tendencies

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries get string?)

structure System where
  tendencies : Entries
  definitions : Entries
  parameters : Std.HashSet String
  /-- The states a pointwise lift made arrays. -/
  lifted : String → Bool

private def op (name : String) (args : List Json) : Json :=
  .obj [("op", .str name), ("args", .arr args)]

private def zero : Json := .num (.int 0)
private def one : Json := .num (.int 1)

private def isZero (value : Json) : Bool := Esm.Rewrite.sameValue value zero
private def isOne (value : Json) : Bool := Esm.Rewrite.sameValue value one

private def sum (terms : List Json) : Json :=
  match terms.filter (fun term => !isZero term) with
  | [] => zero
  | [term] => term
  | terms => op "+" terms

private def product (factors : List Json) : Json :=
  if factors.any isZero then zero
  else match factors.filter (fun factor => !isOne factor) with
    | [] => one
    | [factor] => factor
    | factors => op "*" factors

private def negate (expr : Json) : Json :=
  if isZero expr then zero
  else match expr with
    | .num (.int n) => (Esm.Document.toJNum? (-n) 0).map Json.num |>.getD (op "-" [expr])
    | .num (.dec sign digits exponent) => .num (.dec (!sign) digits exponent)
    | _ => op "-" [expr]

private def difference (a b : Json) : Json :=
  if isZero b then a else if isZero a then negate b else op "-" [a, b]

private def quotient (a b : Json) : Json :=
  if isZero a then zero else op "/" [a, b]

def isTimeDerivative (expr : Json) : Bool :=
  (get expr "op" >>= string?) == some "D" &&
    ((get expr "wrt" >>= string?).getD "t") == "t"

mutual

/-- `expr` with every time derivative in it replaced by what it denotes. One that
`derive` cannot answer stays as written. `active` holds the names whose tendency or
definition is being read. An `ic(…)` is read at the start of the run, so nothing in it
is resolved (esm-spec §11.4.2). -/
private partial def substitute (system : System) (active : List String) (expr : Json) : Json :=
  match expr with
  | .arr items => .arr (items.map (substitute system active))
  | .obj fields =>
    if (get expr "op" >>= string?) == some "ic" then expr
    else if isTimeDerivative expr then
      match get expr "args" with
      | some (.arr [arg]) => (derive system active arg).getD expr
      | _ => expr
    else .obj (fields.map fun (key, value) => (key, substitute system active value))
  | leaf => leaf

/-- The time derivative of `expr`, or none when esm-spec §4.2 gives it no value: the
tendency of a state, the derivative of an observed's definition, zero for a parameter
or a number, and the sum, product and quotient rules. A name in `active` is a cycle. -/
private partial def derive (system : System) (active : List String) (expr : Json) : Option Json := do
  match expr with
  | .num _ => return zero
  | .str name =>
    if active.contains name then none
    else if let some rhs := system.tendencies.lookup name then
      return substitute system (name :: active) rhs
    else if let some rhs := system.definitions.lookup name then
      derive system (name :: active) rhs
    else if system.parameters.contains name then return zero
    else none
  | _ =>
    let d := derive system active
    let .arr args ← get expr "args" | none
    match ← get expr "op" >>= string?, args with
    | "const", [] => match get expr "value" with
      | some (.num _) => return zero
      | _ => none
    | "index", .str name :: subscripts =>
      -- One cell of a lifted state is that cell of its lifted tendency.
      guard (system.lifted name)
      return op "index" ((← d (.str name)) :: subscripts)
    | "+", args => return sum (← args.mapM d)
    | "-", [a] | "neg", [a] => return negate (← d a)
    | "-", a :: rest => rest.foldlM (fun total b => return difference total (← d b)) (← d a)
    | "*", args =>
      let terms ← args.zipIdx.mapM fun (arg, i) =>
        return product ((← d arg) :: args.eraseIdx i)
      return sum terms
    | "/", [a, b] =>
      let da ← d a
      let db ← d b
      if isZero db then return quotient da b
      let numerator := difference (product [da, b]) (product [a, db])
      return quotient numerator (product [b, b])
    | _, _ => none

end

/-- Replace the time derivatives of a right-hand side by what they denote
(esm-libraries-spec §4.7.5 step 3a). `own` is the variable the equation defines: it
cannot be read to define itself. One that has no value stays, for the build to refuse
with `unlowered_operator`. -/
def resolve (system : System) (own : Option String) (expr : Json) : Json :=
  substitute system own.toList expr

end Esm.Flattening.Tendencies
