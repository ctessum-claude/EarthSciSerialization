import Esm.Events.Affects
import Esm.Validity.Sites

/-! # Names that must be declared (esm-spec §4.9.5)

Every free name of every expression must name something: a variable, parameter or
species that §4.6 finds from the component, the independent variable, a coordinate, a
loop symbol, a name a `callback` injects, or the placeholder `_var`. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string? strings)
open Esm.Flatten (isBare isLoop qualifyRef unresolvedCode)
open Esm.Scoping (arguments conventionalCoordinates freeNames opName writtenVariable)

/-- Whether a name may be the instance of an operator model's intermediate for one state:
the path of an operator model, the full name of an unknown, and the path of an unknown
within the operator model (§6.4, "Intermediate equations", points 2 and 5). Which
instances there are is known once the model is flattened. -/
def Scope.namesInstance (scope : Scope) (name : String) : Bool :=
  let parts := Esm.Scoping.segments name
  let isUnknown (path : List String) :=
    (scope.declared[Esm.Scoping.dotted path]?).any fun declared => !declared.isParameter
  scope.components.any fun operator =>
    operator.path.isPrefixOf parts && operator.isOperator &&
      let rest := parts.drop operator.path.length
      (List.range rest.length).any fun split =>
        split != 0 && isUnknown (rest.take split) && isUnknown (operator.path ++ rest.drop split)

/-- Whether a free name read in `component` names something. `initial` admits the
conventional coordinate names, which an initialization equation may read (§4.9.1). -/
def Scope.resolves (scope : Scope) (component : Component) (initial : Bool) (name : String) : Bool :=
  name == "_var" || (qualifyRef scope.registry component.path [] name).isSome ||
    scope.callbacks.contains name || scope.namesInstance name || (initial && conventionalCoordinates.contains name)

/-! ## Subscripts of a left-hand side -/

/-- The plain subscripts of a left-hand side that no `faq` binds and that name no variable
of the component (§6.3.1). `bound` starts with the symbols a right-hand `faq` binds there
(`outputsBoundLeft`). -/
partial def unboundSubscripts (declares : String → Bool) (bound : List String) : Json → List String
  | tree@(.obj fields) =>
    let inner := Esm.Rewrite.loopNames fields ++ bound
    let args := (arguments tree).getD []
    let own := if opName tree == some "index" then
        (args.tail.filterMap string?).filter fun name =>
          isBare name && !inner.contains name && !declares name
      else []
    own ++ args.flatMap (unboundSubscripts declares inner) ++
      ((get tree "expr").map (unboundSubscripts declares inner)).getD []
  | _ => []

/-- The unbound subscripts of an equation. An initialization equation has none: its plain
names may be coordinates. -/
def PlacedEquation.unbound (equation : PlacedEquation) : List String :=
  if equation.isInitial then []
  else (unboundSubscripts equation.component.declaresName
    (outputsBoundLeft equation.lhs equation.rhs) equation.lhs).eraseDups

/-- `unbound_index_symbol`, at the left-hand side. -/
def subscriptFindings (scope : Scope) (equation : PlacedEquation) : List Finding :=
  equation.unbound.map fun symbol =>
    ⟨"unbound_index_symbol", equation.path ++ ["lhs"], [("symbol", .str symbol)],
      (writtenVariable equation.lhs).toList.map fun (name, _) => scope.quote equation.component name⟩

/-! ## Free names -/

/-- The names of an expression that name nothing. On a left-hand side, the plain
subscripts are left to `unboundSubscripts`. -/
def undefinedAt (scope : Scope) (site : Site) : List String :=
  let loops := match site.kind with
    | .target loops => loops ++ unboundSubscripts site.component.declaresName loops site.expr
    | _ => []
  ((freeNames (loops ++ site.bound) site.expr).filter fun name =>
    !(scope.resolves site.component site.initial name || site.free.contains name)).eraseDups

/-- The error code of a name that names nothing. -/
def SiteKind.code (kind : SiteKind) (name : String) : String :=
  match kind with
  | .bound .. => "undefined_variable"
  | .rate => if name.contains '.' then unresolvedCode name else "undefined_parameter"
  | _ => unresolvedCode name

/-- The names of an expression that name nothing, as findings at that expression. The
message of `unresolved_scoped_ref` quotes the reference as written, so no qualified name
is asked of it. -/
def nameFindingsAt (scope : Scope) (site : Site) : List Finding :=
  (undefinedAt scope site).map fun name =>
    let code := site.kind.code name
    let about := match site.kind with
      | .bound side bounded => ([("bound", Json.str side)], [bounded.qualified])
      | _ => ([], [])
    ⟨code, site.path, ("variable", .str name) :: about.1,
      (if code == "unresolved_scoped_ref" then [] else [scope.quote site.component name]) ++ about.2⟩

/-- **An expression has no finding exactly when each of its free names is declared**, is a
loop symbol around it, or is in scope without a declaration. This is for the ordinary
places; a left-hand side has its plain subscripts judged by `unboundSubscripts`. -/
theorem nameFindingsAt_eq_nil_iff (scope : Scope) (site : Site) (ordinary : site.kind = .ordinary) :
    nameFindingsAt scope site = [] ↔
      ∀ name, Esm.Scoping.FreeIn name site.bound site.expr →
        scope.resolves site.component site.initial name = true ∨ name ∈ site.free := by
  have erase (names : List String) : names.eraseDups = [] ↔ names = [] := by
    cases names with
    | nil => simp
    | cons head tail => simp [List.eraseDups_cons]
  simp only [nameFindingsAt, List.map_eq_nil_iff, undefinedAt, ordinary, List.nil_append, erase,
    List.filter_eq_nil_iff, Esm.Scoping.mem_freeNames]
  refine forall₂_congr fun name _ => ?_
  cases scope.resolves site.component site.initial name <;> simp

/-! ## What an equation may define, and what an event may change -/

/-- An equation must not define a parameter (§6.3.1): not by name, by element, inside a
`faq`, under `D`, nor through a scoped reference. -/
def parameterFindings (scope : Scope) (equation : PlacedEquation) : List Finding :=
  match writtenVariable equation.lhs with
  | some (name, _) => match scope.find equation.component name with
    | some declared =>
      if declared.isParameter then
        [⟨"equation_defines_parameter", equation.path ++ ["lhs"], [("variable", .str name)],
          [scope.quote equation.component name]⟩]
      else []
    | none => []
  | none => []

/-- What a name is to an event. -/
def eventKind (scope : Scope) (component : Component) (name : String) : Option Esm.Events.Kind :=
  if name == scope.time then some .unknown
  else (scope.find component name).map fun declared =>
    if declared.isParameter then .parameter else .unknown

/-- Each affect of an event must change an unknown (`Esm.Events.checkAffect`). A name that
names nothing is reported at the `lhs`, a parameter at the affect. -/
def affectFindings (scope : Scope) (component : Component) : List Finding :=
  ["continuous_events", "discrete_events"].flatMap fun field =>
    (items component.node field).flatMap fun (event, index) =>
      ["affects", "affect_neg"].flatMap fun side =>
        (items event side).filterMap fun (affect, position) => do
          let name ← get affect "lhs" >>= string?
          let place := component.at [field, index, side, position]
          let about := ([("variable", Json.str name)], [scope.quote component name])
          match ← Esm.Events.checkAffect (eventKind scope component) name with
          | .affectsParameter => some ⟨"event_affects_parameter", place, about.1, about.2⟩
          | .varUndeclared => some ⟨"event_var_undeclared", place ++ ["lhs"], about.1, about.2⟩

/-! ## Data sources -/

/-- A parameter fed from data must name a data source of the document (§8.5). -/
def dataSourceFindings (document : Json) (declared : Declared) : List Finding :=
  declared.updates.filterMap fun (rule, path) => do
    guard ((get rule "kind" >>= string?) == some "data")
    let source ← get rule "source" >>= string?
    guard ((entries document "data_sources").lookup source).isNone
    return ⟨"data_source_undefined", path,
      [("variable", .str declared.name), ("source", .str source)], []⟩

end Esm.Validity
