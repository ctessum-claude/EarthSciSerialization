import Esm.Flattening.Checks
import Esm.Flattening.LiftEquations

/-! The flattened system written out (esm-libraries-spec §4.7.5 step 4). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- The spatial axes an expression names, in the order it names them: the `dim` of
any node, and a `wrt` other than time. -/
partial def spatialAxes : Json → List String
  | .arr items => items.flatMap spatialAxes
  | tree@(.obj fields) =>
    let own := ["dim", "wrt"].filterMap fun key => get tree key >>= string?
    own.filter (· != "t") ++ fields.flatMap (spatialAxes ·.2)
  | _ => []

/-- Time, then each spatial axis an equation still names, in document order
(esm-libraries-spec §4.7.6). An equation names one while an operator over it, such as
`grad`, is not lowered. -/
def independentVariables (equations : List Equation) : List String :=
  ("t" :: equations.flatMap fun equation => spatialAxes equation.lhs ++ spatialAxes equation.rhs).eraseDups

/-- esm-spec §11.4.3: two explicit initial conditions of one state set no cell twice. -/
def checkInitialCells (indexSets : Entries) : List (String × Json) → Except Failure Unit
  | [] => .ok ()
  | (name, rhs) :: more => do
    for (other, value) in more do
      if other == name then
        match Cells.initialClash (Cells.initialRegion indexSets rhs) (Cells.initialRegion indexSets value) with
        | some true => throw ⟨"conflicting_derivative", s!"two initial conditions set one cell of {name}"⟩
        | some false => pure ()
        | none => throw (unsupported s!"two initial conditions of {name} over cells that cannot be read off")
    checkInitialCells indexSets more

/-- The state and the value of an equation that is an explicit initial condition
(esm-spec §11.4.3): one side is `ic(state)` and the other mentions no `ic`. -/
def explicitInitial (equation : Equation) : Option (String × Json) :=
  match scalarTarget equation.lhs "ic", scalarTarget equation.rhs "ic" with
  | some state, none => if mentionsOp "ic" equation.rhs then none else some (state, equation.rhs)
  | none, some state => if mentionsOp "ic" equation.lhs then none else some (state, equation.lhs)
  | _, _ => none

/-- The equations of the flattened system by what they are for, each list in document
order. An equation is in one of the three. -/
structure Sorted where
  /-- Dynamics and constraints: the equations that do not mention `ic`. -/
  equations : List Equation
  /-- The explicit initial conditions, `field_ics`. -/
  initial : List (String × Json)
  /-- Every other equation that mentions `ic`. -/
  initialization : List Equation

def sortEquations (equations : List Equation) : Sorted where
  equations := equations.filter (!·.mentionsIc)
  initial := (equations.filter (·.mentionsIc)).filterMap explicitInitial
  initialization := equations.filter fun equation => equation.mentionsIc && (explicitInitial equation).isNone

/-- How the left-hand sides of the equations name the unknowns (esm-spec §6.3.1). -/
structure Defined where
  /-- The left-hand sides that name each unknown, bare, through `index` or under `D`. -/
  sides : Std.HashMap String (List Json)
  /-- The unknowns that are a left-hand side themselves, `y ~ …`. -/
  bare : Std.HashSet String
  /-- The unknowns under a time derivative. -/
  differentiated : Std.HashSet String

def Defined.of (equations : List Equation) : Defined where
  sides := equations.foldl (init := {}) fun sides equation =>
    match definitionTarget equation with
    | some name => sides.insert name (equation.lhs :: sides[name]?.getD [])
    | none => sides
  bare := Std.HashSet.ofList (equations.filterMap fun equation => string? equation.lhs)
  differentiated := Std.HashSet.ofList (equations.filterMap (derivativeTarget ·.lhs))

/-- An observed unknown is defined by an equation, bare or element by element, and has no
time derivative on a left-hand side: `observed_variables`. -/
def Defined.isObserved (defined : Defined) (name : String) : Bool :=
  (defined.sides.contains name || defined.bare.contains name) && !defined.differentiated.contains name

/-- What the solver solves for, `state_variables`: every unknown that no bare definition
replaces where it is read. -/
def Defined.isSolved (defined : Defined) (name : String) : Bool := !defined.bare.contains name

/-- An unknown that only a constraint determines: `algebraic_variables`. It is one of
those solved for. -/
def Defined.isAlgebraic (defined : Defined) (name : String) : Bool :=
  defined.isSolved name && !defined.differentiated.contains name && !defined.isObserved name

/-- Two equations for the whole derivative of one state conflict. -/
def checkOneTendency (equations : List Equation) : Except Failure Unit :=
  let (_, twice) := (equations.filterMap (scalarTarget ·.lhs "D")).foldl
    (init := (({} : Std.HashSet String), []))
    fun (seen, twice) name => if seen.contains name then (seen, name :: twice) else (seen.insert name, twice)
  if twice.isEmpty then .ok ()
  else .error ⟨"conflicting_derivative", ", ".intercalate (sortedNames twice)⟩

/-- An unknown with a derivative and a definition has one equation too many (CONFORMANCE
§5.52). The message names it and its equations. -/
def checkOneRole (equations : List Equation) (defined : Defined) : Except Failure Unit :=
  let dynamic := Std.HashSet.ofList (equations.filterMap (scalarTarget ·.lhs "D"))
  match (sortedNames (defined.bare.toList.filter dynamic.contains)).head? with
  | none => .ok ()
  | some name =>
    let spell (equation : Equation) := s!"{Esm.Document.render equation.lhs} ~ {Esm.Document.render equation.rhs}"
    let defining := equations.filter fun equation => definitionTarget equation == some name
    .error ⟨"equation_count_mismatch", s!"{name}: " ++ "; ".intercalate (defining.map spell)⟩

/-- The whole flattened system has as many equations as unknowns (esm-spec §4.9.4). The
equations for the elements of one array count as one. A species that no equation targets
is not counted (esm-libraries-spec §4.6.1). -/
def checkBalance (isSpecies : Variable → Bool) (arrayed : Std.HashSet String) (unknowns : List Variable)
    (equations : List Equation) (defined : Defined) : Except Failure Unit :=
  let counted := unknowns.filter fun var => !isSpecies var || defined.sides.contains var.name
  let count := arrayed.fold (init := equations.length) fun count name =>
    count - ((defined.sides[name]?.getD []).length - 1)
  if counted.length == count then .ok ()
  else
    let missing := sortedNames ((Variable.keys counted).filter (!defined.sides.contains ·))
    let named := if missing.isEmpty then "" else s!"; missing equations for {", ".intercalate missing}"
    .error ⟨"equation_count_mismatch",
      s!"Number of equations ({count}) does not match number of unknowns ({counted.length}){named}"⟩

/-- The parameters that `update.kind: "wiener"` makes random: `brownian_parameters`. -/
def isBrownian (var : Variable) : Bool :=
  (updateRules var.declaration).any fun rule => updateKind rule == some "wiener"

/-- The parameters that any other rule updates: `discrete_parameters`. -/
def isDiscrete (var : Variable) : Bool := !(updateRules var.declaration).isEmpty && !isBrownian var

/-- What kind of system the flattened one is (esm-spec §6.3.1): stochastic when a
parameter is brownian, else differential when a state has a derivative. -/
def systemKind (parameters : List Variable) (defined : Defined) : String :=
  if parameters.any isBrownian then "sde" else if defined.differentiated.isEmpty then "nonlinear" else "ode"

/-- Check the collected system, apply the pointwise lift, resolve the time derivatives on
right-hand sides, and write the fields of the flattened system in that order
(esm-libraries-spec §4.7.5). -/
def encode (document : Json) (roots reactionOwners : List String) (flat : Flat) :
    Except Failure Json := do
  let mut { equations, initial, initialization } := sortEquations flat.equations
  let parameters := flat.decls.filter Variable.isParameter
  let unknowns := flat.decls.filter (fun var => !var.isParameter)
  let unknownNames := Std.HashSet.ofList (Variable.keys unknowns)
  for equation in equations do
    if let some name := definitionTarget equation then
      -- A placeholder that no `operator_compose` expanded is counted below.
      unless name == "_var" || unknownNames.contains name do throw ⟨"equation_defines_parameter", name⟩
  let defined := Defined.of equations
  let isObserved (var : Variable) := defined.isObserved var.name
  let arrayed := Std.HashSet.ofList ((unknowns.filter fun var =>
    !(var.shape?.getD []).isEmpty || (defined.sides[var.name]?.getD []).any writesElements).map (·.name))
  let observed := unknowns.filter isObserved
  let states := unknowns.filter (defined.isSolved ·.name)
  checkOneTendency equations
  checkOneRole equations defined
  let indexSets := entries document "index_sets"
  for var in unknowns do
    if arrayed.contains var.name && defined.sides.contains var.name then
      checkCover indexSets var (defined.sides[var.name]?.getD []).reverse
  checkBalance (reactionOwners.contains ·.owner) arrayed unknowns equations defined
  checkInitialCells indexSets initial
  for (name, _) in initial do
    unless states.any fun var => var.name == name && !isObserved var do
      throw (unsupported s!"initial condition on {name} is not explicit")
  let shapes : Shapes.System := {
    shapes := Std.HashMap.ofList (flat.decls.map fun var => (var.name, var.shape?))
    definitions := Std.HashMap.ofList (equations.filterMap fun equation =>
      (string? equation.lhs).map (·, equation.rhs)) }
  let (lift, lifted) ← liftPointwise shapes indexSets flat
    (states.filter fun var => (var.shape?.getD []).isEmpty && !arrayed.contains var.name) equations
  let grids := Std.HashMap.ofList lift.grids
  -- esm-spec §6.4 "Axes of `_var`" point 4, for a state the lift put on a grid.
  for (operator, authored, axes) in flat.scalarStates do
    let state := (flat.merged.lookup authored).getD authored
    if let some grid := grids[state]? then
      if let some axis := axes.find? (!grid.axes.contains ·) then
        throw ⟨"placeholder_axis_missing", s!"{operator} onto {state} on {grid.axes}: {axis}"⟩
  let targets := equations.map fun equation => scalarTarget equation.lhs "D"
  let shapes := { shapes with
    applications := true
    unread := true
    shapes := lift.grids.foldl (init := shapes.shapes) fun shapes (name, grid) => shapes.insert name (some grid.axes)
    definitions := Std.HashMap.ofList (lifted.filterMap fun equation => (string? equation.lhs).map (·, equation.rhs)) }
  -- §9.6.11: a lift refused on any right-hand side leaves every one as written,
  -- for the build to refuse.
  let sides := lifted.filterMap fun equation =>
    if equation.grid.isSome then none
    else ((string? equation.lhs).orElse fun _ => scalarTarget equation.lhs "D").map (·, equation.rhs)
  let refused ← (sides ++ initial).anyM fun (name, rhs) => do
    let some grid ← elementwiseGrid shapes ((shapes.shapes[name]?).getD none) rhs | return false
    match (Lift.cell shapes grid false [] rhs).run' {} with
    | .ok _ => return false
    | .error failure => if failure.code == "array_shape_mismatch" then return true else throw failure
  let elementwiseGrid (name : String) (rhs : Json) : Except Failure (Option Lift.Grid) :=
    if refused then pure none else elementwiseGrid shapes ((shapes.shapes[name]?).getD none) rhs
  let settle (expr : Json) : Except Failure Json :=
    if refused then pure (Shapes.unmarked expr) else (Shapes.settle shapes [] expr).run' {}
  let settleEquation (equation : Equation) : Except Failure Equation := do
    let name := (string? equation.lhs).orElse fun _ => scalarTarget equation.lhs "D"
    let grid ← match equation.grid, name with
      | none, some name => elementwiseGrid name equation.rhs
      | _, _ => pure none
    -- The lifted side is one term, with every contribution's origins.
    let equation ← match grid with
      | none => pure equation
      | some grid => do
        -- The contributions collapse into the one `faq` (§9.6.11).
        let body ← (Lift.cell shapes grid false [] equation.rhs).run' {}
        pure (equation.withTerms [(grid.wrap body, unionOrigins equation.contributions [])])
    -- A declared scalar's equation is never lifted, so an application in it stands (§9.6.11).
    let scalar := name.any fun name => shapes.shapes[name]? == some (some [])
    let settle := if scalar then pure ∘ Shapes.unmarked else settle
    let terms ← equation.contributions.mapM fun (expr, origins) => return (← settle expr, origins)
    return { equation with lhs := ← settle equation.lhs }.withTerms terms
  equations ← lifted.mapM settleEquation
  initialization ← initialization.mapM settleEquation
  initial ← initial.mapM fun (name, rhs) => do
    let rhs ← match ← elementwiseGrid name rhs with
      | none => pure rhs
      | some grid => grid.wrap <$> (Lift.cell shapes grid false [] rhs).run' {}
    return (name, ← settle rhs)
  let settleVariable (var : Variable) : Except Failure Variable :=
    return { var with declaration := ← settle var.declaration }
  let parameters ← parameters.mapM settleVariable
  let states ← states.mapM fun var => do
    let var ← settleVariable var
    let some grid := grids[var.name]? | return var
    return { var with declaration := set var.declaration "shape" (.arr (grid.axes.map .str)) }
  let observed ← observed.mapM settleVariable
  let tendencies : Tendencies.System := {
    lifted := grids.contains
    tendencies := (targets.zip equations).filterMap fun (target, equation) => target.map (·, equation.rhs)
    definitions := equations.filterMap fun equation => (string? equation.lhs).map (·, equation.rhs)
    parameters := (Variable.keys parameters).foldl Std.HashSet.insert {}
  }
  let resolved (own : Option String) (equation : Equation) : Equation :=
    equation.withTerms (equation.contributions.map fun (expr, origins) =>
      (Tendencies.resolve tendencies own expr, origins))
  equations := (targets.zip equations).map fun (target, equation) =>
    resolved (target.orElse fun _ => string? equation.lhs) equation
  initialization := initialization.map (resolved none)
  initial := initial.map fun (name, rhs) => (name, Tendencies.resolve tendencies none rhs)
  let isArray (name : String) := arrayed.contains name ||
    shapes.definitions[name]?.any fun rhs => opName rhs == some "faq" && hasContent rhs "output_idx"
  checkObservedCycles isArray observed equations
  let algebraic := states.filter (defined.isAlgebraic ·.name)
  let loaders ← parameters.mapM (loaderFields document)
  let references_ (kind : String) := Json.arr (flat.opaqueReferences.filterMap fun (other, name) =>
    if other == kind then some (.str name) else none)
  let metadata := Json.obj [("source_systems", .arr (roots.map Json.str)),
    ("coupling_rules", .arr ((flat.couplingRules.mergeSort (fun a b => a.1 ≤ b.1)).map (Json.str ·.2))), ("operator_applies", references_ "operator_apply"),
    ("callbacks", references_ "callback"), ("merged_variable_renames", .obj (flat.merged.map fun (name, target) =>
      (name, .str target))), ("placeholder_instances", .obj (flat.instances.map fun (name, made) =>
      (name, .arr (made.map (Json.str ·.2)))))]
  let mapOf := Variable.mapOf fun var =>
    if var.isParameter then "parameter" else if isObserved var then "observed"
    else if reactionOwners.contains var.owner then "species" else "state"
  return .obj ([("independent_variables", .arr (independentVariables equations |>.map .str)), ("state_variables", mapOf states),
    ("parameters", mapOf parameters), ("observed_variables", mapOf observed),
    ("algebraic_variables", mapOf algebraic), ("brownian_parameters", mapOf (parameters.filter isBrownian)),
    ("discrete_parameters", mapOf (parameters.filter isDiscrete)), ("equations", .arr (equations.map Equation.encode)),
    ("continuous_events", .arr (flat.events.continuous.map Prod.snd)), ("discrete_events", .arr (flat.events.discrete.map Prod.snd)),
    ("domain", (get document "domain").getD .null), ("metadata", metadata),
    ("index_sets", .obj (indexSets ++ lift.synthetic)), ("template_registry", .obj []),
    ("field_ics", .arr (initial.map fun (name, rhs) => .obj [("target", .str name), ("rhs", rhs)])),
    ("loader_fields", .arr loaders.flatten), ("lifted_shapes", .obj (states.filterMap fun var =>
      grids[var.name]?.map fun grid => (var.name, lift.sizes indexSets grid))),
    ("initialization_equations", .arr (initialization.map Equation.encode)),
    ("system_kind", .str (systemKind parameters defined))] ++
      if flat.guesses.isEmpty then [] else [("guesses", .obj flat.guesses)])

end Esm.Flattening
