import Esm.Flattening.Events
import Esm.Flattening.PerCell

/-! Mounting a component over more index sets (`lift_over`, esm-spec §4.7).

`{"ref": …, "lift_over": H}` evaluates the mounted component in every cell of the index
sets `H`. A variable on `S` then has the shape `H ++ S`, and each equation is read at the
cell. A component mounted inside a lifted one is lifted by both mounts, the outer axes
first. -/

namespace Esm.Flattening.LiftOver

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get set string? strings)

/-- The field that keeps the axes of a mount on the mounted component. -/
def field : String := "lift_over"

/-- Every index set a component runs over: the axes of its shapes, those its loops range
over, and those a mount inside it was lifted over. -/
partial def runsOver : Json → List String
  | .arr items => items.flatMap runsOver
  | tree@(.obj fields) =>
    let named := ["shape", field].flatMap fun key => ((get tree key).map strings).getD []
    let ranges := (entries tree "ranges").filterMap fun (_, range) => get range "from" >>= string?
    named ++ ranges ++ fields.flatMap (runsOver ·.2)
  | _ => []

/-- The axes of a mount: a non-empty list of distinct index sets that the mounted
component does not itself run over. -/
def readAxes (site : String) (component axes : Json) : Except Failure (List String) := do
  let refuse {α : Type} (detail : String) : Except Failure α := .error ⟨"lift_over_invalid", s!"{site}: {detail}"⟩
  let .arr items := axes | refuse "lift_over must be an array"
  let names := items.filterMap string?
  if names.isEmpty || names.length != items.length then refuse "lift_over must name at least one index set"
  if names.eraseDups.length != names.length then refuse "lift_over names an index set twice"
  let own := runsOver component
  if let some axis := names.find? own.contains then refuse s!"the component already runs over {axis}"
  return names

/-- What the lifts of a component are: each mount, by the path of the component it
mounts, with its axes, the outermost first. -/
abbrev Lifts := List (String × List String)

def axesOf (lifts : Lifts) : List String := lifts.flatMap Prod.snd

/-- The lifts of the component at `path`. -/
def liftsOf (mounts : List (String × List String)) (path : String) : Lifts :=
  mounts.filter fun (mount, axes) => inSystem mount path && !axes.isEmpty

/-- How an equation of a component with the lifts `reader` reads a variable on `own` of a
component with the lifts `lifts` (esm-spec §4.7 "Sibling reads"). Mounts that contain
both give both the same cell. Past those, a component lifted over the same axes in the
same order is read at the same cell, and one that is not lifted gives every cell the same
value. To a component around the mount, the axes of the mount are axes of the variable. -/
def reading (reader lifts : Lifts) (own : List String) : PerCell.Reading :=
  let shared := (reader.zip lifts).takeWhile (fun (a, b) => a.1 == b.1) |>.length
  let common := axesOf (reader.take shared)
  let further := axesOf (reader.drop shared)
  let theirs := axesOf (lifts.drop shared)
  if theirs == further then
    if (axesOf lifts ++ own).isEmpty then .scalar else .array (axesOf lifts ++ own) own
  else if theirs.isEmpty then if (common ++ own).isEmpty then .scalar else .outside common own
  else if further.isEmpty then .array (axesOf lifts ++ own) (theirs ++ own)
  else .refused s!"a component lifted over {theirs} is read by one lifted over {further}"

/-- Lift the mounted components of a system: their declarations, equations and guesses.
`mounts` lists each lifted mount by the path of its component. -/
def lift (indexSets : Entries) (mounts : List (String × List String)) (placeholders : String → Option (List String))
    (reactive : String → Bool) (decls : List Variable) (equations : List Equation) (events : Events)
    (guesses : List (String × String × Json)) :
    Except Failure (List Variable × List Equation × List (String × String × Json)) := do
  if mounts.isEmpty then return (decls, equations, guesses)
  let owners := Std.HashMap.ofList (decls.map fun var => (var.name, var.owner))
  let shapes : Shapes.System := {
    shapes := Std.HashMap.ofList (decls.map fun var => (var.name, var.shape?))
    definitions := Std.HashMap.ofList (equations.filterMap fun equation =>
      (string? equation.lhs).map (·, Shapes.unmarked equation.rhs)) }
  let own (name : String) : Option (List String) := ((Shapes.axes shapes [] (.str name)).run {}).1
  let lifted (path : String) := !(liftsOf mounts path).isEmpty
  for path in ((decls.map (·.owner)) ++ equations.map (·.owner)).eraseDups do
    if lifted path && reactive path then
      throw (PerCell.refused s!"{path}: the reactions of a reaction system")
  for (path, _) in events.continuous ++ events.discrete do
    if lifted path then throw (PerCell.refused s!"{path}: an event")
  let frame (path : String) (expressions : List Json) : PerCell.Frame :=
    let reader := liftsOf mounts path
    let stem := PerCell.freshStem expressions
    { cell := (axesOf reader).zipIdx.map fun (axis, i) => (axis, .str s!"{stem}{i}")
      shapes, stem
      outsideByName := false
      reading := fun name =>
        if name == "_var" then
          let own := (placeholders path).getD []
          .array (axesOf reader ++ own) own
        else match owners[name]? with
          | none => .scalar
          | some owner => match own name with
            | some axes => reading reader (liftsOf mounts owner) axes
            | none => .refused s!"the axes of {name} cannot be told" }
  let equations ← equations.mapM fun equation => do
    if !lifted equation.owner then return equation
    let plain := { equation with lhs := Shapes.unmarked equation.lhs }.withTerms
      (equation.contributions.map fun (term, origins) => (Shapes.unmarked term, origins))
    PerCell.equation (frame equation.owner [plain.lhs, plain.rhs]) false plain
  let readsCell (owner : String) (expression : Json) := (referenceNames [] expression).any fun name =>
    (owners[name]?).any fun other => inSystem owner other || lifted other
  let decls' ← decls.mapM fun var => do
    if !lifted var.owner then return var
    for rule in updateRules var.declaration do
      if ["when", "expression"].any fun key => (get rule key).any (readsCell var.owner) then
        throw (PerCell.refused s!"{var.name}: an update that reads the component")
    let some axes := own var.name | throw (PerCell.refused s!"the axes of {var.name} cannot be told")
    let frame := frame var.owner []
    PerCell.declaration frame indexSets (frame.cell.map Prod.fst ++ axes) var
  let guesses ← guesses.mapM fun (owner, name, value) => do
    if !lifted owner then return (owner, name, value)
    let some axes := own name | throw (PerCell.refused s!"the axes of {name} cannot be told")
    let frame := frame owner [value]
    return (owner, name, ← PerCell.whole frame (frame.cell.map Prod.fst ++ axes) axes (Shapes.unmarked value))
  return (decls', equations, guesses)

end Esm.Flattening.LiftOver
