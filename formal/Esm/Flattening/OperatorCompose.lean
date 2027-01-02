import Esm.Flattening.Placeholder
import Esm.Flattening.Cells
import Esm.Coupling.Compose

/-! `operator_compose` (esm-spec §10.2, esm-libraries-spec §4.7.1). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

open Esm.Coupling.Compose in
/-- The `translate` map as authored: `{key: value}` or `{key: {var, factor}}`. -/
def readTranslate (index : Nat) (entry : Json) : Except Failure (List (Entry Json)) := do
  (← readEntries entry "translate").mapM fun (key, value) => match value with
    | .str name => pure ⟨key, name, int 1⟩
    | spec@(.obj _) =>
      match get spec "var" >>= string? with
      | some name => pure ⟨key, name, (get spec "factor").getD (int 1)⟩
      | none => throw (invalid s!"coupling[{index}].translate.{key} names no variable")
    | _ => throw (invalid s!"coupling[{index}].translate.{key} must be a name or an object")

/-- Apply a name map to the whole system and drop the
declarations of the names it moved away (esm-libraries-spec §4.7.1 step 4). -/
def retarget (renames : List (String × String)) (flat : Flat) : Except Failure Flat := do
  if renames.isEmpty then return flat
  let names := Std.HashMap.ofList renames.reverse
  let f := NameMap.replacing fun name => names[name]?.map .str
  { flat with decls := flat.decls.filter fun var => !names.contains var.name }.mapNames f

/-- The `D` of a derivative equation's left-hand side `D(x)`, or of its per-cell
form `faq{k}(D(x[k]))`. -/
partial def derivativeNode (lhs : Json) : Option Json :=
  match opName lhs with
  | some "faq" => (get lhs "expr").bind derivativeNode
  | some "D" => some lhs
  | _ => none

/-- The left-hand side of two merged equations for `target` (esm-libraries-spec
§4.7.1 step 4): the derivative one if there is one, `A`'s when both or neither
are. When one of them is for a whole variable that declares a shape, so is the
merged one, `D(target)` or `target`: the other covers the same elements. -/
def mergedLhs (target : String) (shape : List String) (a b : Json) : Json :=
  let lhs := if (derivativeNode a).isNone && (derivativeNode b).isSome then b else a
  if shape.isEmpty || !(Cells.writesWhole a || Cells.writesWhole b) then lhs
  else match derivativeNode lhs with
    | some derivative => set derivative "args" (.arr [.str target])
    | none => .str target

/-- `A`'s equations for one variable, which may be written region by region: each
with its position among `A`'s equations and whether it took a merge. The merge
rules see them as one equation for that variable. -/
abbrev Group := List (Nat × Equation × Bool)

/-- `A`'s equations grouped by the variable they define, by first appearance. An
equation that defines none is alone. -/
def groupByTarget (equations : List Equation) : List Group :=
  let (groups, _) := equations.zipIdx.foldl (init := (#[], ({} : Std.HashMap String Nat)))
    fun ((groups : Array Group), places) (equation, i) =>
      match definitionTarget equation with
      | none => (groups.push [(i, equation, false)], places)
      | some name => match places[name]? with
        | some place => (groups.modify place (· ++ [(i, equation, false)]), places)
        | none => (groups.push [(i, equation, false)], places.insert name groups.size)
  groups.toList

/-- Replace the last member that `f` accepts; none when it accepts no member. -/
def Group.replaceLast (group : Group) (f : Equation → Option Equation) : Option Group := do
  let (i, updated) ← group.reverse.findSome? fun (i, equation, _) => (f equation).map (i, ·)
  return group.map fun member => if member.1 == i then (i, updated, true) else member

open Esm.Coupling.Compose in
def applyCompose (indexSets : Entries) (roots : List String) (paths : Std.HashSet String)
    (operators : List Placeholder.Operator) (species : Variable → Bool) (index : Nat) (flat : Flat)
    (entry : Json) : Except Failure Flat := do
  let [.str a, .str b] ← readList entry "systems"
    | throw (invalid s!"coupling[{index}].systems must name two systems")
  for system in [a, b] do
    unless paths.contains system do throw ⟨"unresolved_scoped_ref", s!"coupling[{index}].systems: {system}"⟩
  -- A component nested in both systems belongs to the inner one.
  let within (system other path : String) := inSystem system path && !(inSystem system other && inSystem other path)
  let inA := within a b
  let inB := within b a
  let translate ← readTranslate index entry
  -- §10.2: once qualified, every endpoint names a declared variable (or one an
  -- earlier merge renamed away); only a value of `_var` or `B._var` is exempt.
  let previous := Std.HashMap.ofList flat.merged.reverse
  let declared := Std.HashSet.ofList (flat.decls.map (·.name))
  let resolves (name : String) := declared.contains name || previous.contains name
  -- esm-spec §6.4 point 6: an intermediate of `_var` takes no part in the matching.
  let dependent := Std.HashSet.ofList (operators.flatMap fun operator => operator.dependent.map (·.name))
  let resolves (name : String) := resolves name && !dependent.contains name
  for e in translate do
    let key := Esm.Coupling.Compose.qualify a e.key
    unless resolves key do throw ⟨"unresolved_scoped_ref", s!"coupling[{index}].translate: {key}"⟩
    unless isPlaceholder b e.value do
      let value := Esm.Coupling.Compose.qualify b e.value
      unless resolves value do
        throw ⟨"unresolved_scoped_ref", s!"coupling[{index}].translate: {value}"⟩
  let requireMatch ← match get entry "require_match" with
    | none | some .null => pure RequireMatch.absent
    | some (.bool true) => pure .yes
    | some (.bool false) => pure .no
    | _ => throw (invalid s!"coupling[{index}].require_match must be a boolean")
  -- Step 3, placeholder expansion. Without a state, B's equations stay as they are for
  -- the match to report, and a later entry may find them one.
  let flat ← match operators.find? (·.path == b), Placeholder.states species inA flat with
    | some operator, states@(_ :: _) =>
      let flat ← Placeholder.expand operators indexSets paths operator states flat
      pure { flat with expanded := b :: flat.expanded }
    | _, _ => pure flat
  let equations := flat.equations
  let instances := Std.HashSet.ofList (flat.instances.flatMap fun (_, made) => made.map Prod.snd)
  let takesPart (equation : Equation) : Bool := !(definitionTarget equation).any fun name =>
    (dependent.contains name && !(operators.any (·.dependent.any fun other => other.name == name && !other.repeated)))
      || instances.contains name
  -- Steps 2-4: the match decisions, on A's and B's equations as they now
  -- stand, then each matched equation of B merges into the last of A's
  -- equations for its target that writes the same cells.
  -- `Compose.composeTables` computes the decisions through hash tables and
  -- is `Compose.compose` (`composeTables_eq_compose`), which reads `translate`
  -- only through the plan (`compose_of_plan`).
  let aGroups := groupByTarget (equations.filter fun equation => inA equation.slot && takesPart equation)
  let bSlots := equations.filter (inB ·.slot)
  let bEquations := bSlots.zipIdx.filter (takesPart ·.1)
  let shapes := Std.HashMap.ofList (flat.decls.map fun var => (var.name, var.shape?.getD []))
  let renameLoops := fun (names : List (String × String)) subscript =>
    ((mapExpr (replaceNames (names.map fun (name, new) => (name, .str new))) .value subscript).toOption).getD subscript
  let absorb (old equation : Group) (dep : String) (target : Target Json) : Except Failure Group := do
    let [(_, equation, _)] := equation | throw (invalid "B's equations merge one at a time")
    let onto ← equation.mapNames (replaceNames [(dep, .str target.dep)])
    let terms := match target.factor with
      | some factor =>
        if isInt 1 factor then onto.contributions
        else [(op "*" [factor, foldTerms onto.contributions], unionOrigins onto.contributions [])]
      | none => onto.contributions
    let shape := shapes[target.dep]?.getD []
    let merge (old : Equation) : Option Equation := do
      let ours ← Cells.withOwnLoops old.lhs old.rhs
      let theirs ← Cells.withOwnLoops onto.lhs onto.rhs
      guard (Cells.sameCells indexSets shape renameLoops ours theirs)
      return { old with lhs := mergedLhs target.dep shape ours theirs }.withTerms (old.contributions ++ terms)
    match old.replaceLast merge with
    | some merged => return merged
    | none =>
      throw ⟨"conflicting_derivative",
        s!"operator_compose({a} + {b}): {target.dep} is written over different index ranges"⟩
  let result ← composeTables (fun group => group.head?.bind (definitionTarget ·.2.1)) absorb a b
    (fun name => previous[name]?.getD name) translate aGroups (bEquations.map fun (e, i) => [(i, e, false)])
  let aMerged := Std.HashMap.ofList (result.a.toList.flatMap Prod.fst)
  let bKept := Std.HashMap.ofList (result.bKept.flatten.map fun (i, equation, _) => (i, equation))
  let mut moved := result.moved
  let bare := result.bare
  let authored := result.authored
  let unmatched := result.unmatched
  -- Step 5: report what the entry merged.
  let where_ := s!"operator_compose({a} + {b})"
  let names := ", ".intercalate unmatched.reverse
  let mut warnings := flat.warnings
  match report requireMatch authored (authored - unmatched.length) with
  | .clean => pure ()
  | .noMerge => throw ⟨"operator_compose_no_merge", s!"{where_}: {names}"⟩
  | .requireMatchUnmatched => throw ⟨"operator_compose_require_match_unmatched", s!"{where_}: {names}"⟩
  | .partialMerge =>
    warnings := warnings ++ [.obj [("code", .str "operator_compose_partial_merge"),
      ("detail", .str s!"{where_}: {names}")]]
  -- The bare-name fallback keeps the spelling of the side that is a state;
  -- two states are ambiguous (§4.7.1 step 3).
  let observed := Std.HashSet.ofList (equations.filterMap fun equation => match writtenVariable equation.lhs with
    | some (name, false) => some name
    | _ => none)
  let unknowns := Std.HashSet.ofList (Variable.keys (flat.decls.filter (fun var => !var.isParameter)))
  let isState := fun name => unknowns.contains name && !observed.contains name
  let mut inverted : List (String × String) := []
  let mut stateWins : Std.HashSet String := {}
  for (dep, target) in bare.reverse do
    if isState dep then
      if isState target then
        throw ⟨"operator_compose_ambiguous_bare_name", s!"{where_}: {dep}, {target}"⟩
      inverted := (target, dep) :: inverted
      stateWins := stateWins.insert dep
  inverted := inverted.reverse
  moved := moved.reverse.filter (fun (dep, _) => !stateWins.contains dep)
  -- Reassemble in document order, then relocate merged equations whose
  -- dependent variable belongs to a component outside A.
  let mut tagged := #[]
  let mut aPos := 0
  let mut bDone := false
  for equation in equations do
    if inA equation.slot && !takesPart equation then tagged := tagged.push (equation, false)
    else if inA equation.slot then
      if let some updated := aMerged[aPos]? then tagged := tagged.push updated
      aPos := aPos + 1
    else if inB equation.slot then
      unless bDone do
        for (equation, i) in bSlots.zipIdx do
          if !takesPart equation then tagged := tagged.push (equation, false)
          else if let some kept := bKept[i]? then tagged := tagged.push (kept, false)
        bDone := true
    else tagged := tagged.push (equation, false)
  let taggedEquations := tagged.toList
  let flat ← retarget inverted { flat with equations := taggedEquations.map Prod.fst }
  let mut kept : List Equation := []
  let mut relocated : List Equation := []
  let owners := Std.HashMap.ofList (flat.decls.map fun var => (var.name, var.owner))
  for (equation, isMerged) in flat.equations.zip (taggedEquations.map Prod.snd) do
    match isMerged, (definitionTarget equation).bind (owners[·]?) with
    | true, some owner =>
      if !inSystem a owner then relocated := { equation with slot := owner } :: relocated
      else kept := equation :: kept
    | _, _ => kept := equation :: kept
  let equations := appendInSlots roots kept.reverse relocated.reverse
  let flat ← retarget moved { flat with equations }
  let (flat, scopes) ← Placeholder.renameScopes operators paths (moved ++ inverted) flat
  let merged := chain flat.merged (moved ++ inverted ++ scopes)
  let authored ← readEntries entry "translate"
  let translateText := if translate.isEmpty then ""
    else " [translate: " ++ ", ".intercalate (translate.map fun (entry : Entry Json) =>
      let factor := ((authored.lookup entry.key).bind (get · "factor")).map fun factor => s!"*{renderFactor factor}"
      s!"{entry.key}->{entry.value}{factor.getD ""}") ++ "]"
  let rule := s!"operator_compose({a} + {b})" ++ translateText
  let couplingRules := flat.couplingRules ++ [(index, rule)]
  let elementwiseOnly := (if ← nonPointwise index entry then [rootOf a, rootOf b] else []) ++ flat.elementwiseOnly
  return { flat with merged, warnings, couplingRules, elementwiseOnly }

end Esm.Flattening
