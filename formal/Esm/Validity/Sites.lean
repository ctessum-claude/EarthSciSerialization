import Esm.Validity.Document

/-! # Where a document holds expressions (esm-spec §4.9.5)

Every expression of a document has its names checked, wherever it is. This file lists
those places. A rule about expressions is stated once, over this list. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (entries get string? strings)
open Esm.Scoping (frameSymbols mentionsOp opName stencilLoops)

/-- What an undefined bare name is called at a place. -/
inductive SiteKind where
  /-- `undefined_variable`, or `unresolved_scoped_ref` for a name with a `.`. -/
  | ordinary
  /-- A reaction rate: `undefined_parameter`, or `unresolved_scoped_ref`. -/
  | rate
  /-- A bound: `undefined_variable`, whatever the name looks like (§6.3.2). -/
  | bound (side : String) (bounded : Declared)
  /-- A left-hand side. Its plain subscripts are judged by `unboundSubscripts`. -/
  | target (loops : List String)

/-- An expression of a component. -/
structure Site where
  component : Component
  path : List String
  expr : Json
  kind : SiteKind := .ordinary
  /-- Loop symbols bound around the expression. -/
  bound : List String := []
  /-- Names that are loop symbols here when nothing else has them (§4.3.2, "Free loop
  symbols"). -/
  free : List String := []
  /-- Whether the conventional coordinate names may be read here (§4.9.1). -/
  initial : Bool := false

/-- An equation of a component with its place. -/
structure PlacedEquation where
  component : Component
  path : List String
  lhs : Json
  rhs : Json

/-- The fields of a component that hold equations. -/
def Component.equationFields (component : Component) : List String :=
  if component.reaction then ["constraint_equations"] else ["equations", "initialization_equations"]

/-- The equations of one field. -/
def Component.equationsIn (component : Component) (field : String) : List PlacedEquation :=
  (items component.node field).map fun (equation, index) =>
    ⟨component, component.at [field, index], (get equation "lhs").getD .null,
      (get equation "rhs").getD .null⟩

/-- Every equation of a component. -/
def Component.equations (component : Component) : List PlacedEquation :=
  component.equationFields.flatMap component.equationsIn

/-- An initialization equation is one that mentions `ic`, on either side (§11.4.3). -/
def PlacedEquation.isInitial (equation : PlacedEquation) : Bool :=
  mentionsOp "ic" equation.lhs || mentionsOp "ic" equation.rhs

/-- The `output_idx` of a right-hand `faq` binds the subscripts of a left-hand side that
is a direct gather, as in `w[k] ~ faq{k}(…)`. On any other left-hand side it binds
nothing (§6.3.1). -/
def outputsBoundLeft (lhs rhs : Json) : List String :=
  let gather := opName lhs == some "index" &&
    ((Esm.Scoping.arguments lhs).bind (·.head?) >>= string?).isSome
  if gather && opName rhs == some "faq" then
    ((get rhs "output_idx").map strings).getD []
  else []

/-- The two sides of an equation. The loop symbols of a left-hand `faq` are bound over the
right-hand side too (§4.3). -/
def PlacedEquation.sites (equation : PlacedEquation) : List Site :=
  let initial := equation.isInitial || equation.path.contains "initialization_equations"
  let site (side : String) (expr : Json) : Site :=
    { component := equation.component, path := equation.path ++ [side], expr, initial }
  [{ site "lhs" equation.lhs with kind := .target (outputsBoundLeft equation.lhs equation.rhs) },
    { site "rhs" equation.rhs with
      bound := frameSymbols equation.lhs, free := stencilLoops equation.rhs }]

/-- The `update` rules of a declaration, a single one or a list, with their places. -/
def Declared.updates (declared : Declared) : List (Json × List String) :=
  match field? declared.declaration "update" with
  | none => []
  | some (.arr _) => (items declared.declaration "update").map fun (rule, index) =>
      (rule, declared.path ++ ["update", index])
  | some rule => [(rule, declared.path ++ ["update"])]

/-- The expressions of a declaration: its bounds, and the `when`, `expression` and
`unit_conversion` of its updates. -/
def Declared.sites (declared : Declared) : List Site :=
  let bounds := ["lb", "ub"].filterMap fun side => (field? declared.declaration side).map fun expr =>
    { component := declared.owner, path := declared.path ++ [side], expr, kind := .bound side declared : Site }
  let updates := declared.updates.flatMap fun (rule, path) =>
    let own := ["when", "expression"].filterMap fun key => (field? rule key).map fun expr =>
      { component := declared.owner, path := path ++ [key], expr : Site }
    let read := ((field? rule "from").bind (field? · "unit_conversion")).map fun expr =>
      { component := declared.owner, path := path ++ ["from", "unit_conversion"], expr : Site }
    own ++ read.toList
  bounds ++ updates

/-- The expressions of a component's events: conditions, triggers and the right-hand
sides of affects. -/
def Component.eventSites (component : Component) : List Site :=
  let affects (event : Json) (path : List String) : List Site :=
    ["affects", "affect_neg"].flatMap fun field => (items event field).filterMap fun (affect, index) =>
      (field? affect "rhs").map fun expr => { component, path := path ++ [field, index, "rhs"], expr }
  let continuous := (items component.node "continuous_events").flatMap fun (event, index) =>
    let path := component.at ["continuous_events", index]
    (items event "conditions").map (fun (expr, position) =>
      { component, path := path ++ ["conditions", position], expr : Site }) ++ affects event path
  let discrete := (items component.node "discrete_events").flatMap fun (event, index) =>
    let path := component.at ["discrete_events", index]
    (((get event "trigger").bind (field? · "expression")).map fun expr =>
      { component, path := path ++ ["trigger", "expression"], expr : Site }).toList ++ affects event path
  continuous ++ discrete

/-- The expressions of a component outside its tests. -/
def Component.sites (component : Component) : List Site :=
  component.equations.flatMap PlacedEquation.sites ++
    component.declares.flatMap Declared.sites ++
    (entries component.node "guesses").map (fun (name, expr) =>
      { component, path := component.at ["guesses", name], expr : Site }) ++
    component.eventSites ++
    (items component.node "reactions").filterMap fun (reaction, index) =>
      (field? reaction "rate").map fun expr =>
        { component, path := component.at ["reactions", index, "rate"], expr, kind := .rate }

/-- Whether an expression reads `_var`, the placeholder of an operator model (§6.4). -/
partial def readsPlaceholder : Json → Bool
  | .str name => name == "_var"
  | .arr values => values.any readsPlaceholder
  | .obj fields => fields.any (readsPlaceholder ·.2)
  | _ => false

/-- Whether a component is an operator model: one of its own equations reads `_var` (§6.4). -/
def Component.isOperator (component : Component) : Bool :=
  component.equations.any fun equation =>
    readsPlaceholder equation.lhs || readsPlaceholder equation.rhs

end Esm.Validity
