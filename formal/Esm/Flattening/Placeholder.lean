import Esm.Flattening.Coupled
import Esm.Flattening.PerCell
import Esm.Coupling.Compose

/-! The placeholder `_var` of an operator model (esm-spec §6.4).

`operator_compose` puts an *operator model* `B` onto a system `A`. Each equation of `B`
for `_var` is repeated for each state of `A`, and so is each intermediate quantity of
`_var`: an observed unknown of `B` that depends on `_var` has one *instance* per state.
The instance for the state `x` of `B.flux` is `B.x.flux`, with `x` its flattened name. -/

namespace Esm.Flattening.Placeholder

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- The component paths a name runs through, from the longest to the shortest. -/
private def scopesOf (path : String) : List String :=
  (path.splitOn ".").inits.reverse.filterMap fun scope => if scope.isEmpty then none else some (".".intercalate scope)

/-! ## Which unknowns depend on `_var` -/

/-- An unknown of an operator model that depends on `_var`. -/
structure Dependent where
  name : String
  /-- Only an observed unknown has instances (points 1 and 7). -/
  repeated : Bool
  shape : Option (List String)
  definition : Option Json

/-- An operator model of the document's `operator_compose` entries. -/
structure Operator where
  path : String
  /-- The systems it is composed onto. -/
  systems : List String
  /-- The declared shape of `_var`, by the component of the operator model. -/
  declared : List (String × List String)
  /-- The index sets the model uses ("Axes of `_var`", point 2). -/
  used : List String
  /-- Without a declared shape, the most axes an equation gives `_var`. -/
  rank : Nat
  dependent : List Dependent := []

/-- The operator models that are composed onto a system `operator` is composed onto. -/
def peers (operators : List Operator) (operator : Operator) : List Operator :=
  operators.filter fun other => other.path != operator.path && other.systems.any operator.systems.contains

/-- Every name an equation reads or writes. -/
def namesRead (equation : Equation) : List String :=
  referenceNames [] equation.lhs ++ referenceNames [] equation.rhs

/-- What an equation of an operator model defines: the unknown of its left-hand side,
or, for an algebraic constraint, the unknowns in it that no left-hand side defines. An
initialization equation defines nothing. -/
def defines (unknowns algebraic : List String) (equation : Equation) : List String :=
  if equation.mentionsIc then [] else match definitionTarget equation with
    | some name => if unknowns.contains name then [name] else []
    | none => (namesRead equation).filter algebraic.contains

/-- The unknowns reached from `found` in `steps` steps, each from an equation that reads
one already found to an unknown that equation defines. -/
def reach (reads : List (List String × List String)) : Nat → List String → List String
  | 0, found => found
  | steps + 1, found =>
    let next := (reads.flatMap fun (read, defined) => if read.any found.contains then defined else []).filter
      (!found.contains ·)
    if next.isEmpty then found else reach reads steps (found ++ next.eraseDups)

/-- Find the unknowns that depend on `_var`, those of all operator models together: an
equation of one may read the intermediate of another composed onto the same system. -/
def withDependents (flat : Flat) (operators : List Operator) : List Operator :=
  let unknowns (operator : Operator) :=
    flat.decls.filter fun var => inSystem operator.path var.owner && !var.isParameter
  let equations (operator : Operator) := flat.equations.filter (inSystem operator.path ·.slot)
  let reads := operators.flatMap fun operator =>
    let names := Variable.keys (unknowns operator)
    let equations := equations operator
    let defined := equations.filterMap definitionTarget
    let algebraic := names.filter (!defined.contains ·)
    let readable := "_var" :: names ++ (peers operators operator).flatMap (Variable.keys ∘ unknowns)
    equations.map fun equation => ((namesRead equation).filter readable.contains, defines names algebraic equation)
  let found := reach reads flat.decls.length ["_var"]
  let derivatives := flat.equations.filterMap (derivativeTarget ·.lhs)
  operators.map fun operator =>
    let defining (name : String) := (equations operator).filter fun equation =>
      definitionTarget equation == some name
    let dependent := (unknowns operator).filter fun var => found.contains var.name
    { operator with dependent := dependent.map fun var => {
        name := var.name
        repeated := !(defining var.name).isEmpty && !derivatives.contains var.name
        shape := var.shape?
        definition := (defining var.name).findSome? fun equation =>
          if string? equation.lhs == some var.name then some equation.rhs else none } }

/-! ## The axes an operator model is written for -/

/-- The index sets the loops of an expression run over. -/
partial def loopAxes : Json → List String
  | .arr items => items.flatMap loopAxes
  | tree@(.obj fields) =>
    let own := (entries tree "ranges").filterMap fun (_, range) => get range "from" >>= string?
    let integral := if opName tree == some "integral" then
        ["var", "lower", "upper"].filterMap fun key => get tree key >>= string?
      else []
    own ++ integral ++ fields.flatMap (loopAxes ·.2)
  | _ => []

/-- The axes of the array that is an expression, or an operand of it under elementwise
operators only. -/
partial def arrayRank (tree : Json) : Nat :=
  match opName tree with
  | some "makearray" => regionRank tree
  | some "faq" => ((get tree "output_idx").map Esm.Rewrite.Imports.strings).getD [] |>.length
  | some op => if Shapes.structural.contains op && op != "broadcast" then 0
    else (((arguments tree).getD []).map arrayRank).foldl max 0
  | none => 0

/-- The most subscripts a gather of `_var` has. -/
partial def gatherRank : Json → Nat
  | .arr items => (items.map gatherRank).foldl max 0
  | tree@(.obj fields) =>
    let own := match opName tree, arguments tree with
      | some "index", some (.str "_var" :: subscripts) => subscripts.length
      | _, _ => 0
    (fields.map (gatherRank ·.2)).foldl max own
  | _ => 0

/-- The operator models of the `operator_compose` pairs. `placeholders` gives each
component's `placeholder` shape; a component without one has that of the model around it. -/
def operatorModels (pairs : List (String × String)) (indexSets : Entries) (paths : List String)
    (placeholders : String → Option (List String)) (flat : Flat) : List Operator :=
  withDependents flat <| (pairs.map Prod.snd).eraseDups.map fun path =>
    let equations := flat.equations.filter (inSystem path ·.slot)
    let declared := (paths.filter (inSystem path)).filterMap fun component =>
      let around := (scopesOf component).filter (inSystem path)
      (around.findSome? placeholders).map (component, ·)
    let shapes := (flat.decls.filter (inSystem path ·.owner)).flatMap (·.shape?.getD [])
    let loops := (equations.flatMap fun equation => loopAxes equation.lhs ++ loopAxes equation.rhs).filter
      fun axis => (indexSets.lookup axis).isSome
    let ranks := equations.map fun equation =>
      let gathers := max (gatherRank equation.lhs) (gatherRank equation.rhs)
      if scalarTarget equation.lhs "D" == some "_var" then max gathers (arrayRank equation.rhs) else gathers
    { path
      systems := (pairs.filter (·.2 == path)).map Prod.fst
      declared
      used := (declared.flatMap Prod.snd ++ shapes ++ loops).eraseDups
      rank := if declared.isEmpty then ranks.foldl max 0 else 0 }

/-- The added axes of a state on `shape`: those the operator model does not use, unless
its equations give `_var` more axes than the state has of those it uses. -/
def Operator.added (operator : Operator) (shape : List String) : List String :=
  let added := shape.filter (!operator.used.contains ·)
  if operator.rank ≤ shape.length - added.length then added else []

/-! ## The instances -/

/-- The instance for `state` of the unknown `name` of the operator model at `path`. -/
def instanceName (path name state : String) : String :=
  s!"{path}.{state}{name.drop path.length}"

/-- The states of `A` that `_var` stands for: its ODE states, and the species that no
equation determines, in document order. -/
def states (species : Variable → Bool) (inA : String → Bool) (flat : Flat) : List Variable :=
  let differentiated := Std.HashSet.ofList (flat.equations.filterMap (derivativeTarget ·.lhs))
  let determined := Std.HashSet.ofList <| flat.equations.flatMap fun equation =>
    match definitionTarget equation with
    | some name => [name]
    | none => if equation.mentionsIc then [] else namesRead equation
  flat.decls.filter fun var => inA var.owner && !var.isParameter &&
    (differentiated.contains var.name || (species var && !determined.contains var.name))

/-- How the equations of an operator model are read for a state on `shape` (point 3 of
"Axes of `_var`"), for an equation of the component at `path`. None when they are read as
authored. -/
def frame (operators : List Operator) (operator : Operator) (flat : Flat) (shape : List String)
    (path : String) (expressions : List Json) : Option PerCell.Frame := do
  let added := operator.added shape
  let declared := operator.declared.lookup path
  guard (!added.isEmpty || declared.any (· != shape))
  let own (axes : List String) := axes.filter (!added.contains ·)
  let ownVar := match declared with
    | some declared => declared ++ (own shape).filter (!declared.contains ·)
    | none => own shape
  let related := (operator :: peers operators operator).flatMap fun other =>
    other.dependent.map (·, other.added shape)
  let dependents := Std.HashMap.ofList (related.map fun (dependent, gained) => (dependent.name, gained))
  let shapes : Shapes.System := {
    shapes := (Std.HashMap.ofList (flat.decls.map fun var => (var.name, var.shape?.map own))).insert "_var" (some ownVar)
    definitions := Std.HashMap.ofList ((flat.equations.filterMap fun equation =>
        (string? equation.lhs).map (·, equation.rhs)) ++
      related.filterMap fun (dependent, _) => dependent.definition.map (dependent.name, ·)) }
  let declaredShapes := Std.HashMap.ofList (flat.decls.map fun var => (var.name, var.shape?))
  let stem := PerCell.freshStem expressions
  return {
    cell := added.zipIdx.map fun (axis, i) => (axis, .str s!"{stem}{i}")
    shapes, stem
    outsideByName := true
    gathers := declared.map List.length
    reading := fun name =>
      if name == "_var" then .array shape ownVar else
      let axes := match declaredShapes[name]? with
        | some (some axes) => some axes
        | _ => ((Shapes.axes shapes [] (.str name)).run {}).1
      match axes, dependents[name]? with
      | none, _ => .refused s!"the axes of {name} cannot be told"
      | some axes, some gained =>
        let stored := axes.filter (!gained.contains ·) ++ gained
        if stored.isEmpty then .scalar else .array stored (own stored)
      | some [], none => .scalar
      | some axes, none => .outside [] axes }

/-- Refuse a subsystem of the operator model at `path` that has the name of the instance scope
for `state`: its paths would be ambiguous. -/
def scopeNameTaken (paths : Std.HashSet String) (path state : String) : Except Failure Unit :=
  let head := rootOf state
  if paths.contains s!"{path}.{head}" then
    .error ⟨"placeholder_scope_name_taken", s!"{path}.{head} is a subsystem and the scope of the instances for {state}"⟩
  else .ok ()

/-- Repeat the equations of the operator model `operator` for each of `states`, those on
`_var` and those of its intermediates, and give each intermediate its instances. With no
state, they are removed. -/
def expand (operators : List Operator) (indexSets : Entries) (paths : Std.HashSet String)
    (operator : Operator) (states : List Variable) (flat : Flat) : Except Failure Flat := do
  let live := Std.HashSet.ofList (Variable.keys flat.decls)
  let dependent := operator.dependent.filter (live.contains ·.name)
  let inB := inSystem operator.path
  unless dependent.isEmpty do states.forM fun state => scopeNameTaken paths operator.path state.name
  let single := dependent.filter (!·.repeated)
  if states.length > 1 && !single.isEmpty then
    throw ⟨"placeholder_unknown_not_repeated",
      s!"{", ".intercalate (single.map (·.name))} depends on _var, is not observed, and {states.length} states match"⟩
  let repeated := Std.HashSet.ofList ((dependent.filter (·.repeated)).map (·.name))
  let others := (peers operators operator).flatMap fun other =>
    (other.dependent.filter (·.repeated)).map fun dependent => (dependent.name, other.path)
  let perState := Std.HashMap.ofList
    (others ++ (dependent.filter (·.repeated)).map fun dependent => (dependent.name, operator.path))
  let names (state : String) : NameMap := .replacing fun name =>
    if name == "_var" then some (.str state)
    else perState[name]?.map fun path => .str (instanceName path name state)
  let onState (equation : Equation) := inB equation.slot &&
    ((definitionTarget equation).any (fun name => repeated.contains name || states.isEmpty && dependent.any (·.name == name)) ||
      (namesRead equation).any fun name => name == "_var" || others.any (·.1 == name))
  let composes := flat.equations.any fun equation => inB equation.slot && (namesRead equation).contains "_var"
  -- Point 4: a shaped state has every declared index set. The grid of a scalar one is
  -- known after the lift.
  let axes := (operator.declared.flatMap Prod.snd).eraseDups
  let mut scalarStates := flat.scalarStates
  if composes then
    for state in states do
      let shape := state.shape?.getD []
      if shape.isEmpty then scalarStates := scalarStates ++ [(operator.path, state.name, axes)]
      else if let some axis := axes.find? (!shape.contains ·) then
        throw ⟨"placeholder_axis_missing", s!"{operator.path} onto {state.name} on {shape}: {axis}"⟩
  let frameFor (state : Variable) (path : String) (expressions : List Json) : Option PerCell.Frame :=
    let shape := state.shape?.getD []
    if composes && !shape.isEmpty then frame operators operator flat shape path expressions else none
  let equations ← flat.equations.mapM fun equation => do
    if !onState equation then return [equation]
    states.mapM fun state => do
      let equation ← match frameFor state equation.owner [equation.lhs, equation.rhs] with
        | none => pure equation
        | some frame =>
          let plain := { equation with lhs := Shapes.unmarked equation.lhs }.withTerms
            (equation.contributions.map fun (term, origins) => (Shapes.unmarked term, origins))
          PerCell.equation frame true plain
      equation.mapNames (names state.name)
  let declare (var : Variable) (state : Variable) (name : String) : Except Failure Variable := do
    let var ← match frameFor state var.owner [] with
      | none => pure var
      | some frame => match frame.reading var.name with
        | .array stored _ =>
          if frame.cell.isEmpty then pure var else PerCell.declaration frame indexSets stored var
        | _ => pure var
    { var with name }.mapNames (names state.name)
  let decls ← flat.decls.mapM fun var => do
    if repeated.contains var.name then
      states.mapM fun state => declare var state (instanceName operator.path var.name state.name)
    else if dependent.any (·.name == var.name) then states.mapM fun state => declare var state var.name
    else return [var]
  let guesses ← flat.guesses.mapM fun (name, value) => do
    if repeated.contains name then
      states.mapM fun state => return (instanceName operator.path name state.name, ← mapExpr (names state.name) .value value)
    else return [(name, value)]
  let instances := (dependent.filter (·.repeated)).map fun dependent =>
    (dependent.name, states.map fun state => (state.name, instanceName operator.path dependent.name state.name))
  return { flat with
    equations := equations.flatten, decls := decls.flatten, guesses := guesses.flatten
    instances := flat.instances.filter (fun (name, _) => !repeated.contains name) ++ instances
    scalarStates }

/-- Point 4 of "Axes of `_var`" for a state that declares no shape and that the pointwise
lift put on a grid: the grid has every declared index set of the operator model. -/
def checkLiftedStates (flat : Flat) (grid : String → Option (List String)) : Except Failure Unit := do
  for (operator, authored, axes) in flat.scalarStates do
    let state := (flat.merged.lookup authored).getD authored
    if let some lifted := grid state then
      if let some axis := axes.find? (!lifted.contains ·) then
        throw ⟨"placeholder_axis_missing", s!"{operator} onto {state} on {lifted}: {axis}"⟩

/-- Rename names of declared variables wherever they stand, declarations included. Two
declarations that take one name are one, the first. -/
def rename (renames : List (String × String)) (flat : Flat) : Except Failure Flat := do
  if renames.isEmpty then return flat
  let names := Std.HashMap.ofList renames.reverse
  let flat ← flat.mapNames (.replacing fun name => names[name]?.map .str)
  let (decls, _) := flat.decls.foldl (init := (#[], ({} : Std.HashSet String))) fun (kept, seen) var =>
    let name := names[var.name]?.getD var.name
    if seen.contains name then (kept, seen) else (kept.push { var with name }, seen.insert name)
  return { flat with decls := decls.toList }

/-- Point 2: after an entry merged states away, each instance scope takes the name its
state has now. The instances of two states that became one are one definition. Returns
the renames of the instances. -/
def renameScopes (operators : List Operator) (paths : Std.HashSet String) (merged : List (String × String))
    (flat : Flat) : Except Failure (Flat × List (String × String)) := do
  if merged.isEmpty then return (flat, [])
  let moved := Std.HashMap.ofList merged.reverse
  let repeated := operators.flatMap fun operator =>
    (operator.dependent.filter (·.repeated)).map fun dependent => (dependent.name, operator.path)
  let mut gone : List String := []
  let mut renames : List (String × String) := []
  let mut instances := []
  for (name, made) in flat.instances do
    let path := (repeated.lookup name).getD ""
    let mut kept := made.filter fun (state, _) => !moved.contains state
    for (state, instance_) in made do
      if let some survivor := moved[state]? then
        scopeNameTaken paths path survivor
        let renamed := instanceName path name survivor
        renames := renames ++ [(instance_, renamed)]
        if kept.any (·.1 == survivor) then gone := instance_ :: gone else kept := kept ++ [(survivor, renamed)]
    let current := made.map fun (state, _) => moved[state]?.getD state
    instances := instances ++ [(name, current.eraseDups.filterMap fun state => (kept.lookup state).map (state, ·))]
  -- An operator model may already read an instance of one that is not expanded yet.
  let pending := repeated.flatMap fun (name, path) => merged.map fun (state, survivor) =>
    (instanceName path name state, instanceName path name survivor)
  let equations := flat.equations.filter fun equation => !(definitionTarget equation).any gone.contains
  let flat ← rename pending { flat with equations, instances }
  return (flat, renames)

/-- What is left when every `operator_compose` entry has applied: an operator model that
found no state loses its equations for `_var`, and the authored name of an intermediate
with exactly one instance names that instance (point 5). -/
def finish (operators : List Operator) (indexSets : Entries) (paths : Std.HashSet String) (flat : Flat) :
    Except Failure Flat := do
  let flat ← (operators.filter fun operator => !flat.expanded.contains operator.path).foldlM (init := flat)
    fun flat operator => expand operators indexSets paths operator [] flat
  let single := flat.instances.filterMap fun (name, made) => match made with
    | [(_, instance_)] => some (name, instance_)
    | _ => none
  let flat ← rename single flat
  return { flat with merged := chain flat.merged single }

/-- Whether a `variable_map` entry feeds a parameter of an operator model from an
intermediate of another one composed onto the same system. It is read per state, so it
is applied before there are instances. -/
def joins (operators : List Operator) (flat : Flat) (entry : Json) : Bool :=
  match get entry "from" >>= string?, get entry "to" >>= string? with
  | some source, some target =>
    let names := source :: match get entry "transform" with
      | some transform@(.obj _) => referenceNames [] transform
      | _ => []
    let parameter := flat.decls.find? fun var => var.name == target && var.isParameter
    operators.any fun operator => parameter.any (inSystem operator.path ·.owner) &&
      (peers operators operator).any fun other => other.dependent.any fun dependent => names.contains dependent.name
  | _, _ => false

/-! ## References to an instance -/

/-- Whether a name stands in an instance scope: its path goes from an operator model on
to the name of a top-level component that is no subsystem of the model. -/
def inInstanceScope (operators roots : List String) (paths : Std.HashSet String) (name : String) : Bool :=
  operators.any fun path =>
    name.startsWith (path ++ ".") &&
      let rest := (name.drop (path.length + 1)).toString
      let head := rootOf rest
      rest != head && roots.contains head && !paths.contains s!"{path}.{head}"

/-- Point 5: refuse the authored name of an intermediate with several instances or none,
and a name in an instance scope that is no instance. `repeats` is the code for a reader
of the operator model that is not repeated, an event or an update (point 7). -/
def readable (inScope : String → Bool) (flat : Flat) (site : String) (reader : Option String := none) : NameMap :=
  let instances := Std.HashMap.ofList flat.instances
  let known := Std.HashSet.ofList (Variable.keys flat.decls ++ flat.merged.map Prod.fst)
  let check (name : String) : Except Failure Json := do
    if let some made := instances[name]? then
      if made.length > 1 then
        let code := if reader.any fun path => (flat.operators.any fun operator =>
            inSystem operator path && inSystem operator name) then "placeholder_unknown_not_repeated"
          else "placeholder_instance_ambiguous"
        throw ⟨code, s!"{site}: {name} has the instances {", ".intercalate (made.map Prod.snd)}"⟩
      if made.isEmpty then throw ⟨"unresolved_scoped_ref", s!"{site}: {name} has no instance"⟩
    else if !known.contains name && inScope name then
      throw ⟨"unresolved_scoped_ref", s!"{site}: {name} names no instance"⟩
    return .str name
  ⟨fun bound name => if Esm.Flatten.isLoop bound name then .ok (.str name) else check name,
   fun own name => if Esm.Flatten.isLoop own name then .ok (.str name) else check name⟩

/-- Check every name of the system, and of the coupling entries still to be applied. -/
def checkReferences (inScope : String → Bool) (flat : Flat) (pending : List (Nat × Json)) :
    Except Failure Unit := do
  for equation in flat.equations do
    discard (equation.mapNames (readable inScope flat equation.owner))
  for var in flat.decls do
    for key in ["lb", "ub"] do
      discard (rewriteExprField (readable inScope flat var.name) var.declaration key)
    for rule in updateRules var.declaration do
      let f := readable inScope flat var.name (some var.owner)
      discard (rewriteUpdate f rule)
      -- A handler's names are local to its component.
      for name in ((get rule "handler" >>= (get · "read_vars")).map Esm.Rewrite.Imports.strings).getD [] do
        discard (f.ref [] name)
        discard (f.ref [] s!"{var.owner}.{name}")
  for (owner, event) in flat.events.continuous ++ flat.events.discrete do
    discard (mapEvent (readable inScope flat owner (some owner)) event)
  for (name, value) in flat.guesses do
    discard (mapExpr (readable inScope flat name) .value value)
  for (index, entry) in pending do
    let f := readable inScope flat s!"coupling[{index}]"
    let site (node : Json) (key : String) : Except Failure Unit := match get node key with
      | some expr@(.obj _) => discard (mapExpr f .value expr)
      | some (.str name) => discard (f.ref [] name)
      | _ => pure ()
    for key in ["from", "to", "transform"] do site entry key
    for equation in (get entry "connector").elim [] fun connector => (readList connector "equations").toOption.getD [] do
      for key in ["from", "to", "expression"] do site equation key

end Esm.Flattening.Placeholder
