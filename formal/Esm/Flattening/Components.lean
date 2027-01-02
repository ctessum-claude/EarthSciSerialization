import Esm.Flattening.Expressions
import Esm.Flattening.Reactions
import Esm.Validity.Reactions

/-! The components of a document, with the declarations and equations each contributes (esm-libraries-spec §4.7.5 step 1). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- What the namespacing model carries opaquely for each component. -/
structure Payload where
  equations : List Json
  /-- Whether the component is a reaction system, and whether it has reactions. -/
  reaction : Bool
  reacts : Bool := false
  continuous : List Json := []
  discrete : List Json := []
  /-- Starting points of the solve of the initialization system (esm-spec §11.4.3). -/
  guesses : Entries := []
  /-- The declared shape of `_var` (esm-spec §6.4, "Axes of `_var`"). -/
  placeholder : Option (List String) := none
  /-- The index sets the mount of the component lifts it over (esm-spec §4.7). -/
  liftOver : List String := []
  deriving Inhabited

abbrev Component := Esm.Flatten.Component Json Payload

/-- The component's dotted path, the scope its references are read in. -/
def Component.owner (component : Component) : String := Esm.Scoping.dotted component.path

partial def readComponent (path : String) (reaction : Bool) (node : Json) :
    Except Failure (Esm.Flatten.Tree Json Payload) := do
  let declaredVariables ← readEntries node "variables"
  discard (readEntries node "species")
  discard (readEntries node "parameters")
  if (get node "ref").isSome then throw ⟨"unresolved_subsystem_ref", path⟩
  let model ← if reaction then (Reactions.lower node).mapError invalid else pure node
  let decls ← if reaction then readEntries model "variables" else pure declaredVariables
  for (name, declaration) in decls do
    match get declaration "type" with
    | some (.str "unknown") | some (.str "parameter") => pure ()
    | _ => throw (invalid s!"{scopedName path name} has no declared variable type")
    match get declaration "shape" with
    | none | some .null => pure ()
    | some (.arr axes) =>
      unless axes.all (string? · |>.isSome) do
        throw (invalid s!"{scopedName path name} has an invalid shape")
    | _ => throw (invalid s!"{scopedName path name} has an invalid shape")
  let equations ← readList model "equations"
  let children ← (← readEntries node "subsystems").mapM fun (name, child) => do
    return (name, ← readComponent (scopedName path name) ((get child "species").isSome) child)
  return .mk decls {
    equations, reaction, reacts := reaction && hasContent node "reactions"
    continuous := ← readList node "continuous_events"
    discrete := ← readList node "discrete_events"
    guesses := ← readEntries node "guesses"
    placeholder := (get node "placeholder" >>= (get · "shape")).map Esm.Rewrite.Imports.strings
    liftOver := ((get node "lift_over").map Esm.Rewrite.Imports.strings).getD [] } children

structure Variable where
  name : String
  owner : String
  declaration : Json

def Variable.isParameter (var : Variable) : Bool :=
  (get var.declaration "type" >>= string?) == some "parameter"

/-- The index sets the declaration names, or `none` when it declares no shape. -/
def Variable.shape? (var : Variable) : Option (List String) :=
  match get var.declaration "shape" with
  | some (.arr axes) => some (axes.filterMap string?)
  | _ => none

def Variable.keys (decls : List Variable) : List String := decls.map (·.name)

/-- Each variable with its declaration, the `role` it plays in the flattened system and
the component that declared it, its `source_system`. -/
def Variable.mapOf (role : Variable → String) (decls : List Variable) : Json :=
  .obj (decls.map fun var => (var.name,
    set (set var.declaration "role" (.str (role var))) "source_system" (.str var.owner)))

/-- Map the names of an update rule. A registered handler is outside the document, so
the names it reads stay as authored. -/
def rewriteUpdate (f : NameMap) (rule : Json) : Except Failure Json := do
  let .obj _ := rule | throw (invalid "update rule must be an object")
  let rule ← rewriteExprField f rule "when" .update
  let rule ← rewriteExprField f rule "expression" .update
  withField (fun binding => rewriteExprField f binding "unit_conversion") rule "from"

def Variable.mapNames (f : NameMap) (var : Variable) : Except Failure Variable := do
  let declaration ← rewriteExprField f var.declaration "lb"
  let declaration ← rewriteExprField f declaration "ub"
  let declaration ← withField (fun value => match value with
    | .arr rules => .arr <$> rules.mapM (rewriteUpdate f)
    | rule => rewriteUpdate f rule) declaration "update"
  return { var with declaration }

def int (value : Nat) : Json := .num (.int value)

def updateRules (declaration : Json) : List Json :=
  match get declaration "update" with
  | none | some .null => []
  | some (.arr rules) => rules
  | some rule => [rule]

def updateKind (rule : Json) : Option String := get rule "kind" >>= string?

def isDataFed (var : Variable) : Bool :=
  (updateRules var.declaration).any fun rule => updateKind rule == some "data"

/-- How many records a data-fed parameter receives (§8.5.1): two when its record
shape begins with a record axis. -/
def recordCount (document : Json) (var : Variable) (temporal : Json) : Except Failure Nat := do
  let isRecordAxis (name : String) :=
    match (entries document "index_sets").lookup name >>= (get · "records") with
    | some (.bool true) => true
    | _ => false
  let axes := var.shape?.getD []
  if axes.tail.any isRecordAxis then throw ⟨"record_axis_misplaced", var.name⟩
  unless axes.head?.any isRecordAxis do return 1
  if (get temporal "start").isNone then throw ⟨"record_axis_time_invariant_source", var.name⟩
  return 2

def loaderFields (document : Json) (var : Variable) : Except Failure (List Json) := do
  let rules := (updateRules var.declaration).filter fun rule => updateKind rule == some "data"
  if rules.length > 1 then throw (unsupported s!"{var.name} has multiple data update rules")
  rules.mapM fun rule => do
    let some source := get rule "source" >>= string?
      | throw (invalid s!"{var.name} has a data update without a source")
    let sourceDeclaration := ((entries document "data_sources").lookup source).getD .null
    let binding := (get rule "from").getD .null
    let some fileVariable := get binding "file_variable" >>= string?
      | throw (invalid s!"{var.name} has a data update without file_variable")
    let temporal := (get sourceDeclaration "temporal").getD .null
    let writtenCount := (get binding "records_per_sample").orElse fun _ => get temporal "records_per_sample"
    let records ← recordCount document var temporal
    if let some count := writtenCount then
      unless Esm.Rewrite.sameValue count (int records) do
        throw ⟨"records_per_sample_invalid", s!"{var.name} receives {records} record(s)"⟩
    let cadence := match temporal with | .null => "const" | _ => "discrete"
    let fields := [("name", .str var.name), ("owner", .str var.owner),
      ("source", .str source), ("file_variable", .str fileVariable),
      ("cadence", .str cadence), ("records_per_sample", int records)]
    return .obj (fields ++ ((get binding "unit_conversion").map ("unit_conversion", ·)).toList)

end Esm.Flattening
