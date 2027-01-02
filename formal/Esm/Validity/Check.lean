import Esm.Validity.Balance
import Esm.Validity.Coupling
import Esm.Validity.Reactions
import Esm.Validity.Shapes
import Esm.Validity.Tests
import Esm.Validity.Units
import Esm.Validity.Versions

/-! # Which documents are valid (esm-spec §4.9)

`validate` gives every error of a document that satisfies the schema and that loads. The
document is valid exactly when there is none. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string?)
open Esm.Scoping (derivativeTarget)

/-- The kind of a model (§6.3.1): `sde` when a parameter has a `wiener` update, else
`nonlinear` when no equation writes a time derivative, else `ode`. -/
def systemKind (component : Component) : String :=
  if component.declares.any fun declared => declared.isParameter &&
      declared.updates.any fun (rule, _) => (get rule "kind" >>= string?) == some "wiener" then "sde"
  else if component.equations.any fun equation => (derivativeTarget equation.lhs).isSome then "ode"
  else "nonlinear"

/-- A `system_kind` that a model declares is its kind (`system_kind_mismatch`). The
deprecated `pde` is ignored. -/
def systemKindFindings (component : Component) : List Finding :=
  match get component.node "system_kind" >>= string? with
  | some declared =>
    if component.reaction || declared == "pde" || declared == systemKind component then []
    else [⟨"system_kind_mismatch", component.at ["system_kind"],
      [("declared", .str declared), ("derived", .str (systemKind component))], []⟩]
  | none => []

/-- An `id` names one node of the document (§4.7). Each expression that holds a node with a
repeated `id` has a finding. -/
def nodeIdFindings (sites : List Site) : List Finding :=
  let all := sites.map fun site => (site.path, nodeIds site.expr)
  let counts := all.foldl (init := ({} : Std.HashMap String Nat)) fun map (_, ids) =>
    ids.foldl (fun map id => map.insert id (map.getD id 0 + 1)) map
  all.flatMap fun (path, ids) => ids.eraseDups.filterMap fun id =>
    if counts.getD id 0 > 1 then some ⟨"duplicate_node_id", path, [("id", .str id)], []⟩ else none

/-- The two forms of a resolved document that the rules read. -/
structure Views where
  /-- With the calls of defined operators as written. -/
  written : Json
  /-- With every call replaced by what its definition gives (§9.6.4). -/
  expanded : Json
  /-- The index sets that a data source sizes (§8.9.4). -/
  sourced : List String := []

/-- The names an observed unknown is only another spelling of. -/
def aliasOf (scope : Scope) (classes : Classification) (name : String) : Option String :=
  match classes.definitions[name]? with
  | some [equation] => match equation.rhs with
    | .str other => some (((scope.find equation.component other).map (·.qualified)).getD other)
    | _ => none
  | _ => none

/-- Whether a name is one that the solver integrates or solves for: an unknown that no
equation defines. -/
def isSolved (scope : Scope) (classes : Classification) (component : Component) (name : String) : Bool :=
  ((scope.find component name).map fun found =>
    !found.isParameter && !classes.definitions.contains found.qualified).getD false

/-- **Every error of a document.** -/
def validate (views : Views) : List Finding :=
  let scope := Scope.of views.expanded [views.written, views.expanded]
  let written := Scope.of views.written [views.written, views.expanded]
  let extent := loadExtent views.sourced scope
  let parts := scope.components
  let declared := parts.flatMap Component.declares
  let sites := parts.flatMap Component.sites
  let equations := parts.flatMap Component.equations
  let writers := scope.writers
  let classes := classify writers
  let reads := scope.reads classes
  let units := scope.declaredUnits
  let derivatives := writers.filterMap fun writer =>
    if writer.derivative && !writer.equation.component.reaction then
      writer.target.map fun name => (writer.equation.component.path.headD "", name)
    else none
  nameFindings scope.document ++ reservedFindings scope ++
    defaultFindings extent scope ++ declared.flatMap declaredUnitFindings ++
    declared.flatMap defaultUnitFindings ++
    declared.flatMap (boundFindings scope reads) ++ declared.flatMap (dataSourceFindings scope.document) ++
    equations.flatMap (parameterFindings scope) ++ equations.flatMap (subscriptFindings scope) ++
    sites.flatMap (nameFindingsAt scope) ++ parts.flatMap (affectFindings scope) ++
    (sites.flatMap fun site =>
      nodeFindings scope (aliasOf scope classes) (isSolved scope classes site.component) site) ++
    parts.flatMap (placeholderFindings scope) ++ sites.flatMap constUnitFindings ++ sites.flatMap arityFindings ++
    sites.flatMap (initialFindings scope) ++
    ((written.components.flatMap Component.equations).flatMap fun equation =>
      bareArrayFindings written equation ++ alignmentFindings written extent equation) ++
    nodeIdFindings (written.components.flatMap Component.sites) ++
    parts.flatMap nullReactionFindings ++ parts.flatMap speciesFindings ++
    parts.flatMap reactionInitialFindings ++ parts.flatMap systemKindFindings ++
    (if (items scope.document "coupling").any fun (entry, _) =>
        (get entry "type" >>= string?) == some "coupling_import" then []
      else (conflictingDerivatives scope derivatives).map fun name =>
        ⟨"conflicting_derivative", [], [("species", .str name)], [name]⟩) ++
    balanceFindings scope writers ++ cycleFindings scope (scope.observedGraph classes reads) ++
    unitFindings scope classes units ++ couplingFindings scope ++
    parts.flatMap (testFindings scope extent)

/-- Whether a definition reads its own variable, or some definitions read each other, and
all those reads are a recurrence candidate (§4.3.1.1, §4.3.1.2): the cycle check lets it
pass, and the rules of recurrences judge it (`Esm.Expr.Recurrence`). -/
def hasRecurrence (views : Views) : Bool :=
  let scope := Scope.of views.expanded [views.written, views.expanded]
  let classes := classify scope.writers
  let edges := (scope.reads classes).map fun _ targets => targets.filter (classes.definitions.contains ·)
  !(cyclesOf edges).isEmpty && (cyclesOf (scope.observedGraph classes edges)).isEmpty

/-- Every warning of §4.8.6 of a document. -/
def warnings (views : Views) : List Finding :=
  let scope := Scope.of views.expanded [views.written, views.expanded]
  literalWarnings scope (classify scope.writers) scope.declaredUnits

/-- A document is valid when it has no error. -/
def Valid (views : Views) : Prop := validate views = []

end Esm.Validity
