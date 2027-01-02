import Esm.Validity.Sites

/-! # Classification, and cycles among definitions (esm-spec §6.3.1, §4.9.6, §4.9.7)

An unknown whose time derivative an equation writes is a state. Any other unknown that an
equation names on its left-hand side is *observed*: the right-hand side defines it. The
definitions make a graph, with an edge from each observed unknown to those its definition
reads. A cycle in the graph has no order of evaluation. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (get string? strings)
open Esm.Flatten (isLoop qualifyRef)
open Esm.Scoping (arguments children opName referenceNames writtenVariable)

/-- The kind of a system (§6.3.1): `sde` when a parameter is brownian, else `ode` when an
equation writes a time derivative, else `nonlinear`. -/
def kindOf (brownian differentiated : Bool) : String :=
  if brownian then "sde" else if differentiated then "ode" else "nonlinear"

/-! ## The graph -/

/-- What one name reads. -/
abbrev Graph := Std.HashMap String (List String)

/-- Names without repeats, in Unicode code-point order. -/
def sortedNames (names : List String) : List String :=
  names.eraseDups.mergeSort (fun a b => decide (a ≤ b))

/-- The cycles that a depth-first search meets, in the order it meets them. The search
takes its roots, and the successors of each node, in code-point order, so every
implementation meets the same ones (§4.9.7). A cycle is its path with the first name
repeated at the end. -/
partial def cyclesOf (graph : Graph) : List (List String) :=
  ((sortedNames graph.keys).foldl (fun state root => visit [] state root) (({} : Std.HashSet String), [])).2.reverse
where
  visit (ancestors : List String) (state : Std.HashSet String × List (List String)) (name : String) :
      Std.HashSet String × List (List String) :=
    if ancestors.contains name then
      (state.1, (name :: (ancestors.takeWhile (· != name)).reverse ++ [name]) :: state.2)
    else if state.1.contains name then state
    else
      let after := (sortedNames (graph[name]?.getD [])).foldl (visit (name :: ancestors)) state
      (after.1.insert name, after.2)

#guard cyclesOf (.ofList [("b", ["a"]), ("a", ["c", "b"]), ("c", [])]) == [["a", "b", "a"]]
#guard cyclesOf (.ofList [("a", ["a"])]) == [["a", "a"]]
#guard cyclesOf (.ofList [("a", ["b", "c"]), ("b", ["c"]), ("c", [])]) == []

/-! ## Recurrences -/

/-- The reads an expression makes of `name` through `index`: for each, whether it has a
subscript that is not a plain name. -/
partial def indexReads (name : String) (bound : List String) : Json → List Bool
  | tree@(.obj fields) =>
    let own := match opName tree, arguments tree with
      | some "index", some (.str operand :: subscripts) =>
        if operand == name && !isLoop bound name then
          [subscripts.any fun subscript => (string? subscript).isNone]
        else []
      | _, _ => []
    own ++ (children fields).flatMap (indexReads name (Esm.Rewrite.loopNames fields ++ bound))
  | _ => []

/-- The graph without the edges of recurrences (§4.9.6). An array that reads its own
elements through `index` is a recurrence candidate (§4.3.1.1), and its edge to itself is
dropped. So are the edges inside a recurrence group candidate (§4.3.1.2): two or more
arrays that all reach each other, where every edge between them has an `index` read, and
an `index` read of a member by a member, itself included, has a subscript that is not a
plain name. Whether the recurrence is well
founded is another check (`Esm.Expr.Recurrence`). `definitions` are the right-hand sides
with qualified names. -/
partial def dropRecurrences (arrayed : String → Bool) (definitions : Std.HashMap String (List Json))
    (graph : Graph) : Graph :=
  let reads (source target : String) := (definitions[source]?.getD []).flatMap (indexReads target [])
  let graph := graph.map fun source targets =>
    if arrayed source && targets.contains source && !(reads source source).isEmpty then
      targets.filter (· != source)
    else targets
  let rec reach (seen : Std.HashSet String) (name : String) : Std.HashSet String :=
    (graph[name]?.getD []).foldl (init := seen) fun seen next =>
      if seen.contains next then seen else reach (seen.insert next) next
  let onCycle := graph.keys.filterMap fun name =>
    let reached := reach {} name
    if reached.contains name then some (name, reached) else none
  let reached := Std.HashMap.ofList onCycle
  let groupOf (name : String) := (reached[name]?.map fun after => onCycle.filterMap fun (other, back) =>
    if after.contains other && back.contains name then some other else none).getD []
  let exempt := Std.HashSet.ofList ((onCycle.map Prod.fst).filter fun name =>
    let group := groupOf name
    let edges := group.flatMap fun source =>
      ((graph[source]?.getD []).filter group.contains).map (reads source)
    group.length ≥ 2 && group.all arrayed && edges.all (!·.isEmpty) && (edges ++ group.map fun name => reads name name).any (·.any id))
  if exempt.isEmpty then graph
  else graph.map fun source targets =>
    if exempt.contains source then targets.filter fun target => !(groupOf source).contains target
    else targets

/-! ## The definitions of a document -/

/-- An equation with the unknown it writes. -/
structure Writer where
  equation : PlacedEquation
  /-- The qualified name of the variable its left-hand side names. -/
  target : Option String
  /-- Whether it writes the variable's time derivative. -/
  derivative : Bool

/-- The equations of every component, without the initialization ones. -/
def Scope.writers (scope : Scope) : List Writer :=
  (scope.components.flatMap Component.equations).filterMap fun equation =>
    if equation.isInitial || equation.path.contains "initialization_equations" then none
    else
      let written := writtenVariable equation.lhs
      some ⟨equation, written.bind fun (name, _) => (scope.find equation.component name).map (·.qualified),
        (written.map Prod.snd).getD false⟩

/-- The unknowns of a document by what their equations say of them. -/
structure Classification where
  /-- The unknowns whose time derivative some equation writes. -/
  states : Std.HashSet String
  /-- The definitions of the observed unknowns, each with its component. -/
  definitions : Std.HashMap String (List PlacedEquation)

/-- The classification of §6.3.1. An equation of any component may write a derivative. -/
def classify (writers : List Writer) : Classification :=
  let states := Std.HashSet.ofList (writers.filterMap fun writer =>
    if writer.derivative then writer.target else none)
  let definitions := writers.foldl (init := ({} : Std.HashMap String (List PlacedEquation)))
    fun map writer => match writer.target with
      | some name => if writer.derivative || states.contains name then map
        else map.insert name ((map[name]?.getD []) ++ [writer.equation])
      | none => map
  ⟨states, definitions⟩

/-- The names a definition reads, qualified; a name that resolves to no declaration is no
edge (§4.9.7), and neither is a loop symbol of the left-hand side (§4.3). -/
def Scope.readsOf (scope : Scope) (equation : PlacedEquation) : List String :=
  (referenceNames (Esm.Scoping.frameSymbols equation.lhs) equation.rhs).filterMap fun name =>
    (scope.find equation.component name).map (·.qualified)

/-- Every read of every definition. -/
def Scope.reads (scope : Scope) (classes : Classification) : Graph :=
  classes.definitions.map fun _ equations => sortedNames (equations.flatMap scope.readsOf)

/-- Rename the references of an expression to their qualified names, so that reads made in
two components can be compared. -/
partial def Scope.qualified (scope : Scope) (component : Component) : Json → Json
  | .str name => .str (((scope.find component name).map (·.qualified)).getD name)
  | .arr values => .arr (values.map (scope.qualified component))
  | .obj fields => .obj (fields.map fun (key, value) =>
      if ["op", "output_idx", "fn", "wrt", "dim", "name"].contains key then (key, value)
      else (key, scope.qualified component value))
  | leaf => leaf

/-- Whether a definition makes its variable an array: it has a shape, or a right-hand
side that is a `faq` with output indices. -/
def Scope.isArrayed (scope : Scope) (classes : Classification) (name : String) : Bool :=
  (scope.declared[name]?.map fun declared => !declared.shape.isEmpty).getD false ||
    (classes.definitions[name]?.getD []).any fun equation =>
      Esm.Scoping.writesElements equation.lhs ||
        (opName equation.rhs == some "faq" &&
          !((get equation.rhs "output_idx").map strings |>.getD []).isEmpty)

/-- The edges between observed unknowns, without those of recurrences. -/
def Scope.observedGraph (scope : Scope) (classes : Classification) (reads : Graph) : Graph :=
  let edges := reads.map fun _ targets => targets.filter (classes.definitions.contains ·)
  -- Only a name on some cycle can have a recurrence edge to drop.
  if (cyclesOf edges).isEmpty then edges
  else dropRecurrences (scope.isArrayed classes)
    (classes.definitions.map fun _ equations =>
      equations.map fun equation => scope.qualified equation.component equation.rhs) edges

private def cycleFinding (code : String) (path : List String) (cycle names : List String) : Finding :=
  ⟨code, path, [("cycle", .arr (cycle.map .str))], names.eraseDups⟩

/-- **The dependency cycles of a document.** A cycle among the definitions of one component
is `observed_cycle` at that component (§4.9.6); one finding for each component. A cycle
that leaves its component is `circular_dependency` at `/models` (§4.9.7); one finding for
the document. -/
def cycleFindings (scope : Scope) (graph : Graph) : List Finding :=
  let owner (name : String) := ((scope.declared[name]?.map (·.owner.path)).getD [])
  let local_ := scope.components.filterMap fun component => do
    guard (!component.reaction)
    let own := graph.filter fun name _ => owner name == component.path
    let cycle ← (cyclesOf (own.map fun _ targets => targets.filter own.contains)).head?
    let short := cycle.map fun name => ((scope.declared[name]?).map (·.name)).getD name
    return { cycleFinding "observed_cycle" component.location short cycle with }
  let crossing := (cyclesOf graph).find? fun cycle => cycle.any fun name => owner name != owner (cycle.headD "")
  local_ ++ (crossing.map fun cycle => cycleFinding "circular_dependency" ["models"] cycle cycle).toList

end Esm.Validity
