import Esm.Flattening.Collect
import Esm.Flattening.LiftOver
import Esm.Flattening.VariableMap
import Esm.Flattening.Connectors
import Esm.Flattening.OperatorCompose

/-! Flattening a loaded document (esm-libraries-spec §4.7.5). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- What the coupling entries start from: the components' declarations, equations, events
and guesses, each name in full and each mounted component lifted over the index sets of
its mount. -/
structure Assembly where
  time : String
  roots : List String
  components : List Component
  names : Std.HashSet String
  composed : List (String × String)
  flat : Flat

/-- The component paths. -/
def Assembly.paths (assembly : Assembly) : List String := assembly.components.map (·.owner)

/-- The reaction systems among them. -/
def Assembly.reactionOwners (assembly : Assembly) : List String :=
  (assembly.components.filter (·.payload.reactionParticipants.isSome)).map (·.owner)

/-- The declared shape of `_var` in the component at `path`, lifted with the component. -/
def Assembly.placeholder (assembly : Assembly) (path : String) : Option (List String) := do
  let component ← assembly.components.find? (·.owner == path)
  let shape ← component.payload.placeholder
  let outer := assembly.components.filter fun other => inSystem other.owner path
  return outer.flatMap (·.payload.liftOver) ++ shape

/-- Steps 1 and 2 of esm-libraries-spec §4.7.5: collect the components and read every
reference in the scope of the component that writes it. -/
def assemble (document : Json) : Except Failure Assembly := do
  let models ← readEntries document "models"
  let reactions ← readEntries document "reaction_systems"
  discard (readEntries document "coupling_roles")
  let roots := (models ++ reactions).map Prod.fst
  if roots.isEmpty then throw (invalid "flatten requires a model or reaction system")
  let modelTrees ← models.mapM fun (name, node) => return (name, ← readComponent name false node)
  let reactionTrees ← reactions.mapM fun (name, node) => return (name, ← readComponent name true node)
  let components : List Component := Esm.Flatten.components (modelTrees ++ reactionTrees)
  let qualified := Esm.Flatten.qualifiedDecls components
  let decls : List Variable := qualified.map fun (name, owner, declaration) =>
    ⟨name, owner, declaration⟩
  let nameList := Esm.Flatten.qualifiedNames components
  let names := Std.HashSet.ofList nameList
  if names.size != nameList.length then throw (invalid "duplicate qualified variable name")
  let time := (Esm.Document.independentVariable? document).getD "t"
  -- §4.9.1.1: no declaration at any depth spells the independent variable or `_var`.
  for component in components do
    for (name, _) in component.decls do
      if name == time || name == "_var" then
        throw ⟨"reserved_variable_name", scopedName component.owner name⟩
  let composed := (← readList document "coupling").filterMap fun entry =>
    match get entry "type", get entry "systems" with
    | some (.str "operator_compose"), some (.arr [.str a, .str b]) => some (a, b)
    | _, _ => none
  let assembly : Assembly := { time, roots, components, names, composed, flat := { decls, equations := [] } }
  -- A reference may give the name of an instance before it is made (esm-spec §6.4).
  let paths := Std.HashSet.ofList assembly.paths
  let inScope := Placeholder.inInstanceScope (composed.map Prod.snd).eraseDups roots paths
  let registry := Esm.Flatten.Registry.ofSets (components.map (·.path)) nameList
    (documentCoordinates document time) time
  let registry := { registry with contains := fun name => registry.contains name || inScope name }
  let decls ← decls.mapM fun var =>
    Variable.mapNames (qualify registry (Esm.Scoping.segments var.owner)) var
  let componentEquations ← components.mapM (readEquations registry)
  checkReactionConflicts composed components componentEquations
  let equations := componentEquations.flatten
  let parameterNames := Std.HashSet.ofList (Variable.keys (decls.filter Variable.isParameter))
  for equation in equations do
    if (definitionTarget equation).any parameterNames.contains then
      throw ⟨"equation_defines_parameter", (definitionTarget equation).getD ""⟩
  let events ← readEvents registry components
  let guesses ← components.mapM fun component => do
    let scope := qualify registry component.path
    component.payload.guesses.mapM fun (name, value) =>
      return (component.owner, scopedName component.owner name, ← mapExpr scope .value value)
  let indexSets := entries document "index_sets"
  for component in components do
    for axis in component.payload.placeholder.getD [] do
      unless (indexSets.lookup axis).isSome do throw ⟨"undefined_index_set", s!"{component.owner}: {axis}"⟩
  let mounts := (components.map fun component => (component.owner, component.payload.liftOver)).filter
    (!·.2.isEmpty)
  let reactive (path : String) := components.any fun component =>
    component.owner == path && component.payload.reactionParticipants.any (!·.isEmpty)
  let placeholders (path : String) := (components.find? (·.owner == path)).bind (·.payload.placeholder)
  let (decls, equations, guesses) ←
    LiftOver.lift indexSets mounts placeholders reactive decls equations events guesses.flatten
  return { assembly with flat := { decls, equations, events, guesses := guesses.map Prod.snd } }

/-- A coupling entry as loaded and as authored, with its position in `coupling`. -/
abbrev CouplingEntry := (Json × Json) × Nat

def CouplingEntry.kind (entry : CouplingEntry) : String := (get entry.1.1 "type" >>= string?).getD ""

/-- The coupling entries, each of a known kind. -/
def couplingEntries (document authored : Json) : Except Failure (List CouplingEntry) := do
  let coupling ← readList document "coupling"
  let authored ← readList authored "coupling"
  if coupling.length != authored.length then throw (unsupported "expanded coupling library")
  let entries : List CouplingEntry := (coupling.zip authored).zipIdx
  for entry in entries do
    unless (["operator_compose", "couple", "variable_map"] ++ opaqueKinds.map Prod.fst).contains entry.kind do
      throw (invalid s!"coupling[{entry.2}] has an unknown type {entry.kind}")
  return entries

/-- Apply the `variable_map` entries that feed an operator model from an intermediate of
another one (esm-spec §6.4), and return the indices of those applied. A replaced parameter
can make another entry such an edge. -/
def applyJoins (document : Json) (assembly : Assembly) (apply : Flat → CouplingEntry → Except Failure Flat)
    (entries : List CouplingEntry) : Except Failure (Flat × List Placeholder.Operator × List Nat) := do
  let operators := Placeholder.operatorModels assembly.composed (Esm.Rewrite.Imports.entries document "index_sets")
    assembly.paths assembly.placeholder assembly.flat
  let edges := entries.filter (·.kind == "variable_map")
  let init := ({ assembly.flat with operators := operators.map (·.path) }, operators, [])
  edges.foldlM (init := init) fun (flat, operators, applied) _ => do
    let (flat, applied) ← edges.foldlM (init := (flat, applied)) fun (flat, applied) entry => do
      if applied.contains entry.2 || !Placeholder.joins operators flat entry.1.1 then return (flat, applied)
      return (← apply flat entry, entry.2 :: applied)
    return (flat, Placeholder.withDependents flat operators, applied)

/-- Step 3: apply the coupling entries. They apply by kind, each kind in the order of
`coupling` (esm-libraries-spec §4.7). -/
def couple (document : Json) (entries : List CouplingEntry) (assembly : Assembly) : Except Failure Flat := do
  let indexSets := Esm.Rewrite.Imports.entries document "index_sets"
  let { roots, time, names, .. } := assembly
  let paths := Std.HashSet.ofList assembly.paths
  let rootRanks := Std.HashMap.ofList roots.zipIdx
  let (flat, operators, joined) ← applyJoins document assembly (fun flat ((entry, authored), index) =>
    applyVariableMap names rootRanks time index flat entry authored) entries
  let reactionOwners := assembly.reactionOwners
  let species := fun (var : Variable) => reactionOwners.contains var.owner
  let flat ← (entries.filter (·.kind == "operator_compose")).foldlM (init := flat) fun flat ((entry, _), index) =>
    applyCompose indexSets roots paths operators species index flat entry
  let flat ← Placeholder.finish operators indexSets paths flat
  let pending := entries.filter fun entry => !joined.contains entry.2
  let named := pending.filter fun entry => ["couple", "variable_map"].contains entry.kind
  let inScope := Placeholder.inInstanceScope (operators.map (·.path)) roots paths
  unless operators.isEmpty do
    Placeholder.checkReferences inScope flat (named.map fun ((entry, _), index) => (index, entry))
  -- An instance can be named from here on, and so can a name that was merged away.
  let names := (Variable.keys flat.decls ++ flat.merged.map Prod.fst).foldl Std.HashSet.insert names
  let flat ← (pending.filter (·.kind == "couple")).foldlM (init := flat) fun flat ((entry, _), index) =>
    applyCouple names roots time index flat entry
  let flat ← (pending.filter (·.kind == "variable_map")).foldlM (init := flat)
    fun flat ((entry, authored), index) => applyVariableMap names rootRanks time index flat entry authored
  return entries.foldl (init := flat) fun flat ((entry, _), index) => recordOpaque index flat entry

/-- Flatten a loaded document, with the warnings flattening reports
(`operator_compose_partial_merge`). `authored` is the document before its definitions were
expanded. The declaration keys are checked at load. -/
def flatten (document authored : Json) : Except Failure (Json × List Json) := do
  let assembly ← assemble document
  let flat ← couple document (← couplingEntries document authored) assembly
  return (← encode document assembly.roots assembly.reactionOwners flat, flat.warnings)

end Esm.Flattening
