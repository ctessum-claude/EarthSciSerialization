import Esm.Units.Reduce
import Esm.Units.Strings
import Esm.Units.Canonical
import Esm.Units.Grammar
import Esm.Units.ScalarCheck
import Esm.Validity.Bounds
import Esm.Validity.Faq

/-! # Units of a document (esm-spec §4.8.3–4.8.6)

The unit of an expression is known, or it is undeterminable, or the expression adds,
compares or equates quantities that cannot agree. The verdicts of operands and the rules
that combine them are those of `Esm.Units.ScalarCheck`, where they are proved to keep
their meaning when the units of the inputs are rescaled. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Scoping (arguments opName scalarTarget)
open Esm.Units (U Dim Axis)
open Esm.Units.ScalarCheck (Verdict Compatible checkExtrema checkKnown checkPure)

/-! ## Literals -/

/-- How a number without a unit is read. Today it is neutral: it takes the unit of what it
is added to, and a product with it is undeterminable. In the reading that will replace
this one it is a pure number, except for zero, which stays neutral (§4.8.6). -/
inductive LiteralRule where
  | neutral
  | pure
  deriving BEq

/-- The unit of a number without a unit. -/
def LiteralRule.unit (rule : LiteralRule) (value : Rat) : Option U :=
  if rule == .pure && value != 0 then some .one else none

/-- The exact value of a constant exponent (§4.8.3, `^`): a number, a `const` whose unit is
dimensionless at scale 1, or `+`, `-`, `*`, `/` of such. -/
partial def constantValue (expr : Json) : Option Rat :=
  match expr with
  | .num value => some (numberValue value)
  | _ => do
    let op ← opName expr
    if op == "const" then
      let .num value ← get expr "value" | none
      match get expr "units" with
      | none | some .null => return numberValue value
      | some units =>
        let .ok unit := Esm.Units.resolve (← string? units) | none
        guard (unit.Agree .one)
        return numberValue value
    else
      let values ← (← arguments expr).mapM constantValue
      match op, values with
      | "+", first :: rest => return rest.foldl (· + ·) first
      | "*", first :: rest => return rest.foldl (· * ·) first
      | "-", [value] => return -value
      | "-", first :: rest => return rest.foldl (· - ·) first
      | "/", [numerator, denominator] =>
        if denominator == 0 then none else return numerator / denominator
      | _, _ => none

/-! ## Rules for one operator -/

/-- The operands must have one unit, angles included: `concat`, `makearray`. -/
def checkSame (operands : List (Option U)) : Verdict :=
  match operands.filterMap id with
  | [] => .ok none
  | first :: rest => if rest.all fun unit => unit.Agree first then .ok (some first)
    else .error .dimensionMismatch

/-- The argument of `sin`, `cos` and `tan` is a plane angle at any scale, or a pure
number. -/
def checkAngle (unit : U) : Verdict :=
  if unit.dim = Dim.of .rad then .ok (some .one) else if unit.Agree .one then .ok (some .one)
  else .error .dimensionMismatch

/-- A product, and a quotient from left to right: undeterminable when an operand is. -/
def combine (op : U → U → U) (operands : List (Option U)) : Option U := do
  match ← operands.mapM id with
  | [] => none
  | first :: rest => some (rest.foldl op first)

/-- An exponent is dimensionless. A constant one raises the unit of the base; with any
other the result is undeterminable. -/
def checkPower (base exponent : Option U) (value : Option Rat) : Verdict :=
  if exponent.any fun unit => unit.dim ≠ 0 then .error .dimensionMismatch
  else .ok (do return (← base).rpow (← value))

/-- The sum-like operation of a `faq`: its `semiring`, else its `reduce`, else `+`. -/
def faqSum (faq : Json) : String :=
  match get faq "semiring" >>= string? with
  | some "sum_product" => "+"
  | some "max_product" | some "max_sum" => "max"
  | some "min_sum" => "min"
  | some "bool_and_or" => "or"
  | some other => other
  | none => (get faq "reduce" >>= string?).getD "+"

/-- The unit of a `faq` from that of its body. -/
def faqUnit (faq : Json) (body : Option U) : Option U :=
  if inventsValues faq || (get faq "key").isSome then none
  else match faqSum faq with
    | "+" | "max" | "min" => body
    | "or" => if (get faq "expr").isSome then some .one else none
    | "*" => body.filter fun unit => unit.Agree .one
    | _ => none

/-- The functions whose argument is a pure number, and whose result is one. -/
def strictTranscendentals : List String :=
  ["log", "log10", "exp", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh",
    "gamma", "loggamma", "erf", "erfc"]

/-- The unit of an operator's result from those of its operands. An operator without a rule
has an undeterminable result, never a dimensionless one. -/
def operatorUnit (op : String) (operands : List (Option U)) : Verdict :=
  let first := operands.head?.join
  let both := checkExtrema (operands.map .ok)
  if ["+", "-", "min", "max"].contains op then both
  else if op == "*" then .ok (combine U.mul operands)
  else if op == "/" then .ok (combine U.div operands)
  else if ["<", "<=", ">", ">=", "==", "!="].contains op then both.map fun _ => some .one
  else if ["sign", "and", "or", "not"].contains op then .ok (some .one)
  else if ["abs", "ic", "Pre", "index", "reshape", "transpose"].contains op then .ok first
  else if op == "sqrt" then .ok (first.map (·.rpow (1 / 2)))
  else if op == "concat" then checkSame operands
  -- The condition has no part in the unit of the result.
  else if op == "ifelse" then checkExtrema (operands.tail.map .ok)
  else if strictTranscendentals.contains op then match first with
    | some unit => checkPure unit
    | none => .ok (some .one)
  else if ["sin", "cos", "tan"].contains op then match first with
    | some unit => checkAngle unit
    | none => .ok (some .one)
  else if ["asin", "acos", "atan"].contains op then match first with
    | some unit => (checkPure unit).map fun _ => some (.base .rad)
    | none => .ok (some (.base .rad))
  else if op == "atan2" then (checkSame operands).map fun _ => some (.base .rad)
  else .ok none

/-! ## Expressions -/

/-- What the unit of an expression is read from. -/
structure UnitScope where
  rule : LiteralRule
  /-- The unit of a name; `none` when it declares none. -/
  unitOf : String → Option U
  /-- The unit of an axis, for `partial` and `integral`. -/
  axisUnit : String → Option U
  /-- The name of time. -/
  time : String

/-- **The unit of an expression** (§4.8.3). `bound` are the loop symbols around it, which
have no unit. Every operand is checked, also where its unit has no part in the result. -/
partial def UnitScope.unit (scope : UnitScope) (bound : List String) (expr : Json) : Verdict :=
  (read expr).map (·.map U.reduce)
where
  read (expr : Json) : Verdict :=
  match expr with
  | .num value => .ok (scope.rule.unit (numberValue value))
  | .str name => .ok (if Esm.Flatten.isLoop bound name then none else scope.unitOf name)
  | .obj fields => match opName expr with
    | none => .ok none
    | some op => do
      let inner := Esm.Rewrite.loopNames fields ++ bound
      let listed (key : String) := match get expr key with
        | some (.arr values) => values
        | _ => []
      let operands ← (listed "args").mapM (scope.unit inner)
      let power := checkPower operands.head?.join (operands[1]?).join
        ((listed "args")[1]?.bind constantValue)
      match op with
      | "const" => match get expr "units" >>= string? with
        | some units => .ok (Esm.Units.resolve units).toOption
        | none => match get expr "value" with
          | some (.num value) => .ok (scope.rule.unit (numberValue value))
          | _ => .ok none
      | "^" => power
      | "makearray" => checkSame (← (listed "values").mapM (scope.unit inner))
      | "broadcast" => match get expr "fn" >>= string? with
        | some "^" => power
        | some fn => operatorUnit fn operands
        | none => .ok none
      | "faq" =>
        let part (key : String) : Verdict := ((get expr key).map (scope.unit inner)).getD (.ok none)
        let _ ← part "filter"
        let body ← part "expr"
        .ok (faqUnit expr body)
      -- A derivative by time is compared by `checkSides`; time declares no unit.
      | "D" => .ok none
      | "partial" =>
        .ok (do return (← operands.head?.join).div (← scope.axisUnit (← get expr "wrt" >>= string?)))
      | "integral" =>
        .ok (do return (← operands.head?.join).mul (← scope.axisUnit (← get expr "var" >>= string?)))
      | _ => operatorUnit op operands
  | _ => .ok none

/-! ## Equations -/

/-- The two sides of an equation agree (§4.8.3). When the left-hand side is the time
derivative of `x`, no unit of time can make them agree if `[x]` over the unit of the
right-hand side has an axis other than time (§4.8.4). -/
def checkSides (left right : Option U) (derivative : Bool) : Bool :=
  match left, right with
  | some left, some right =>
    if derivative then Axis.all.all fun axis => axis == .s || left.dim axis == right.dim axis
    else decide (Compatible left right)
  | _, _ => true

/-- Whether an equation passes: each side has a unit or an undeterminable one, and the two
sides agree. -/
def equationAgrees (scope : UnitScope) (lhs rhs : Json) : Bool :=
  let frame := Esm.Scoping.frameSymbols lhs
  -- A `D` inside the `faq` of an array equation is undeterminable, as `D` is anywhere else.
  let body := if opName lhs == some "faq" then (get lhs "expr").getD .null else lhs
  let state := if Esm.Scoping.isTimeDerivative lhs then (arguments lhs).bind (·.head?) else none
  match scope.unit frame (state.getD body), scope.unit frame rhs with
  | .ok left, .ok right => checkSides left right state.isSome
  | _, _ => false

/-! ## Rates -/

/-- The value of a whole-number coefficient. -/
private def order? (entry : Json) : Option Int :=
  match get entry "stoichiometry" with
  | some (.num (.int value)) => some value
  | _ => none

/-- A rate that is one name, times its substrates to their orders, has the dimension of
the first substrate over time (§7.4). Dimensions only: the rate may hold unit factors of
its own. Not checked when a unit is not declared, when an order is not a whole number, or
when the first substrate is dimensionless. -/
def rateAgrees (scope : UnitScope) (reaction : Json) : Bool :=
  (do
    let rate ← scope.unitOf (← get reaction "rate" >>= string?)
    let substrates := (items reaction "substrates").map Prod.fst
    let parts ← substrates.mapM fun entry => do
      return ((← scope.unitOf (← get entry "species" >>= string?)), ← order? entry)
    let (first, _) ← parts.head?
    guard (first.dim ≠ 0)
    let product := parts.foldl (fun (unit : U) (part : U × Int) => unit.mul (part.1.rpow part.2)) rate
    return decide (product.dim = (first.div (.base .s)).dim)).getD true

/-! ## The document -/

/-- The declared unit of every variable, species and parameter, by qualified name. One that
does not parse is undeterminable, and is an error of its own. -/
def Scope.declaredUnits (scope : Scope) : Std.HashMap String U :=
  scope.declared.fold (init := {}) fun map name declared =>
    match get declared.declaration "units" >>= string? with
    | some units => match Esm.Units.resolve units with
      | .ok unit => map.insert name unit.reduce
      | .error _ => map
    | none => map

/-- The unit scope of a component: the units its references declare (§4.8.4), and seconds
for time (§4.9.1). -/
def Scope.unitScope (scope : Scope) (declared : Std.HashMap String U) (rule : LiteralRule)
    (component : Component) : UnitScope :=
  let unitOf (name : String) : Option U :=
    if name == scope.time then some (.base .s)
    else (scope.find component name).bind fun found => declared[found.qualified]?
  let axisUnit (name : String) : Option U := (unitOf name).orElse fun _ => do
    let units ← (entries scope.document "coordinates").lookup name >>= (get · "units") >>= string?
    (Esm.Units.resolve units).toOption
  { rule, unitOf, axisUnit, time := scope.time }

/-- A place where units are checked. -/
structure UnitSite where
  component : Component
  /-- Where a mismatch is reported. -/
  path : List String
  /-- Where the warning of §4.8.6 is reported. -/
  site : List String
  agrees : UnitScope → Bool

/-- The places where units are checked (§4.8.6, "Check sites"): every equation and every
rate. A mismatch in the definition of an observed unknown of the component is reported at
the variable, and any other at the equation or reaction (§4.8.4). -/
def unitSites (classes : Classification) (component : Component) : List UnitSite :=
  let equations := component.equations.map fun equation =>
    let own := (string? equation.lhs).filter fun name =>
      component.declaresName name && classes.definitions.contains (component.qualify name)
    { component, site := equation.path
      path := match own with
        | some name => component.at ["variables", name]
        | none => equation.path
      agrees := fun scope => equationAgrees scope equation.lhs equation.rhs : UnitSite }
  let rates := (items component.node "reactions").map fun (reaction, index) =>
    let path := component.at ["reactions", index]
    { component, path, site := path
      agrees := fun scope => match scope.unit [] ((get reaction "rate").getD .null) with
        | .ok _ => scope.rule == .pure || rateAgrees scope reaction
        | .error _ => false : UnitSite }
  equations ++ rates

/-- **`unit_inconsistency`**: a place where the units provably disagree. -/
def unitFindings (scope : Scope) (classes : Classification) (declared : Std.HashMap String U) :
    List Finding :=
  (scope.components.flatMap (unitSites classes)).filterMap fun site =>
    if site.agrees (scope.unitScope declared .neutral site.component) then none
    else
      let about : Entries := if site.path == site.site then []
        else [("variable", .str (site.path.getLastD ""))]
      some ⟨"unit_inconsistency", site.path, about, []⟩

/-- **`units_dimensionless_literal_mismatch`**, a warning: a place that passes today and
fails when a number without a unit is a pure number (§4.8.6). -/
def literalWarnings (scope : Scope) (classes : Classification) (declared : Std.HashMap String U) :
    List Finding :=
  (scope.components.flatMap (unitSites classes)).filterMap fun site =>
    if site.agrees (scope.unitScope declared .neutral site.component) &&
        !site.agrees (scope.unitScope declared .pure site.component) then
      some ⟨"units_dimensionless_literal_mismatch", site.site, [], []⟩
    else none

/-! ## Unit strings -/

/-- Whether a field holds a unit string that §4.8.2 does not read. -/
def badUnits (node : Json) (key : String) : Bool :=
  match get node key >>= string? with
  | some units => !(Esm.Units.resolve units).isOk
  | none => false

/-- `unit_parse_error` of a declaration, in its `units` or its `default_units`. -/
def declaredUnitFindings (declared : Declared) : List Finding :=
  if badUnits declared.declaration "units" || badUnits declared.declaration "default_units" then
    [⟨"unit_parse_error", declared.path, [("variable", .str declared.name)], []⟩]
  else []

/-- The temperature unit with a zero of its own that a unit string spells, if it spells
one. `degC` and `degF` have the units of a temperature difference (§4.8.1), so only the
spelling tells that a number in one of them is not that number of kelvins. -/
def offsetUnit (units : String) : Option String :=
  match Esm.Units.parseChars units.toList with
  | .ok (.sym name) => if ["degC", "degF"].contains name then some name else none
  | _ => none

/-- A declared `default_units` is the unit of `units`, in another spelling at most
(`unit_inconsistency`; `default_units` in `esm-schema.json`). Nothing converts a
`default`. -/
def defaultUnitFindings (declared : Declared) : List Finding :=
  let read (key : String) : Option (U × Option String) := do
    let units ← get declared.declaration key >>= string?
    return (← (Esm.Units.resolve units).toOption, offsetUnit units)
  match read "units", read "default_units" with
  | some (unit, zero), some (given, givenZero) =>
    if unit.Agree given && zero == givenZero then []
    else [⟨"unit_inconsistency", declared.path, [("variable", .str declared.name)], []⟩]
  | _, _ => []

/-- `unit_parse_error` of a `const` node, at the expression field that holds it
(§4.8.5). -/
def constUnitFindings (site : Site) : List Finding :=
  if (nodesOf "const" site.expr).any (badUnits · "units") then
    [⟨"unit_parse_error", site.path, [], []⟩]
  else []

end Esm.Validity
