import Esm.Flattening.Coupled
import Esm.Coupling.Couple

/-! `couple` (esm-spec §10.3, esm-libraries-spec §4.7.2). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

abbrev Head := String × String × Json

def Equation.toCouple (equation : Equation) : Esm.Coupling.Couple.Equation Head Contribution :=
  ⟨(equation.owner, equation.slot, equation.lhs), equation.contributions⟩

def Equation.ofCouple (equation : Esm.Coupling.Couple.Equation Head Contribution) : Equation :=
  let (owner, slot, lhs) := equation.head
  ({ owner, slot, lhs, rhs := .null, contributions := [] } : Equation).withTerms equation.terms

private theorem scalarTarget_str (name head : String) : scalarTarget (.str name) head = none := by
  simp [scalarTarget, opName, Esm.Rewrite.Imports.get, Esm.Rewrite.Imports.objectFields]

private theorem opName_of_scalarTarget {node : Json} {head v : String}
    (h : scalarTarget node head = some v) : opName node = some head := by
  unfold scalarTarget at h
  split at h
  · rename_i name _ hop _
    split at h
    · simp_all
    · simp at h
  · simp at h

/-- The adapter's instance of the generic connector application over JSON
terms. `applyCouple` runs it on the whole equation pool; a new definition goes
last and is filed in its owner's slot afterwards (`appendInSlots`). The laws
are proven here, so every theorem of `Esm.Coupling.Couple` holds of this
instance, about the pool the connector acts on. -/
def coupleOps (decls : Std.HashMap String Variable) :
    Esm.Coupling.Couple.Ops Head Contribution where
  tendencyOf head := scalarTarget head.2.2 "D"
  definitionOf head := match head.2.2 with
    | .str name => some name
    | _ => none
  isUnknown target := match decls[target]? with
    | some var => !var.isParameter
    | none => false
  scale terms term := (times (foldTerms terms) term.1, unionOrigins terms term.2)
  newDefinition target :=
    let owner := (decls[target]?.map (·.owner)).getD ""
    (owner, rootOf owner, .str target)
  place equation equations := equations ++ [equation]
  implicitReads equation :=
    let lhs := equation.head.2.2
    let implicit := match lhs with
      | .str _ => false
      | lhs => !(Esm.Coupling.Couple.explicitHeads.contains ((opName lhs).getD ""))
    if implicit then referenceNames [] lhs ++ equation.terms.flatMap (referenceNames [] ∘ Prod.fst)
    else []
  definition_not_tendency head x defines := by
    obtain ⟨owner, slot, lhs⟩ := head
    cases lhs <;> simp_all [scalarTarget_str]
  newDefinition_defines _ := rfl
  place_inserts equation equations := ⟨equations, [], by simp, rfl⟩

open Esm.Coupling.Couple in
/-- The connector rules for the adapter's own instance: `additive` and
`multiplicative` are refused exactly when no equation of the pool is
`D(to)`, and `replacement` exactly when one is, `to` is no declared unknown, or
`to` occurs in an implicit equation of the pool.
The value statements (`additive_adds`, `multiplicative_scales_last`,
`replacement_sets_value`) hold of this instance too: they take a valuation of
the JSON terms, and `multiplicative_scales_last` also the evaluator's law that
the collapsed term is the product. -/
private theorem coupleOps_rules (decls : Std.HashMap String Variable)
    (eqs : List (Esm.Coupling.Couple.Equation Head Contribution)) (target : String) (term : Contribution) :
    (∀ transform, transform ≠ .replacement →
      (apply (coupleOps decls) eqs target transform term = .error transform.noTendency ↔
        ∀ e ∈ eqs, scalarTarget e.head.2.2 "D" ≠ some target)) ∧
    (apply (coupleOps decls) eqs target .replacement term = .error .replacementNotAlgebraic ↔
      (∃ e ∈ eqs, scalarTarget e.head.2.2 "D" = some target) ∨ (coupleOps decls).isUnknown target = false ∨
        ∃ e ∈ eqs, (coupleOps decls).implicitMention e target = true) :=
  ⟨fun transform scaling => (needs_tendency (coupleOps decls) eqs target term transform scaling).1,
    (replacement_refused_iff_implicit (coupleOps decls) eqs target term).1⟩

/-- The adapter's implicit-equation test is exactly the Q-148 one (esm-spec
§10.3): the left side is not a bare name and its `op` is not `D`, `ic`, `index`
or `faq`, and `x` occurs free (`Occurs`: under no node that binds it, in any field
that holds an expression, or as a join name) on the left side or in a contribution
of the right side. -/
theorem coupleOps_implicitMention (decls : Std.HashMap String Variable)
    (equation : Esm.Coupling.Couple.Equation Head Contribution) (x : String) :
    (coupleOps decls).implicitMention equation x = true ↔
      ((∀ name, equation.head.2.2 ≠ .str name) ∧
        (opName equation.head.2.2).getD "" ∉ ["D", "ic", "index", "faq"]) ∧
      (Occurs x [] equation.head.2.2 ∨ ∃ t ∈ equation.terms, Occurs x [] t.1) := by
  obtain ⟨⟨owner, slot, lhs⟩, terms⟩ := equation
  simp only [Esm.Coupling.Couple.Ops.implicitMention, Esm.Coupling.Couple.Ops.implicitNames,
    coupleOps, Esm.Coupling.Couple.explicitHeads]
  cases lhs with
  | str name => simp [scalarTarget_str]
  | obj fields =>
    by_cases hD : (scalarTarget (.obj fields) "D").isSome
    · have hop : opName (.obj fields) = some "D" := opName_of_scalarTarget (Option.get_mem hD)
      simp [hD, hop]
    · simp only [Bool.not_eq_true] at hD
      simp [hD, List.mem_flatMap, mem_referenceNames]
  | _ => simp [scalarTarget, opName, Esm.Rewrite.Imports.get, Esm.Rewrite.Imports.objectFields,
      List.mem_flatMap, mem_referenceNames]

/-- What `applyCouple` runs is the specification: one indexed step of the pool
equals `apply (coupleOps decls)` on the pool's equation list, since `coupleOps`
places a new definition last. -/
theorem coupleOps_pool_apply (decls : Std.HashMap String Variable)
    (pool : Esm.Coupling.Couple.Pool (coupleOps decls)) (target : String)
    (transform : Esm.Coupling.Couple.Transform) (term : Contribution) :
    (pool.apply target transform term).map (·.equations.toList) =
      Esm.Coupling.Couple.apply (coupleOps decls) pool.equations.toList target transform term :=
  pool.apply_eq_apply (fun _ _ => rfl) target transform term

/-- The same over a whole sequence of connector equations, as `applyCouple`'s
loop runs them: folding the indexed steps over a pool equals folding `apply`
over its equation list, the first refusal included. -/
theorem coupleOps_pool_fold (decls : Std.HashMap String Variable)
    (steps : List (String × Esm.Coupling.Couple.Transform × Contribution))
    (pool : Esm.Coupling.Couple.Pool (coupleOps decls)) :
    (steps.foldlM (fun (p : Esm.Coupling.Couple.Pool (coupleOps decls)) s => p.apply s.1 s.2.1 s.2.2)
        pool).map (·.equations.toList) =
      steps.foldlM (fun eqs s => Esm.Coupling.Couple.apply (coupleOps decls) eqs s.1 s.2.1 s.2.2)
        pool.equations.toList := by
  induction steps generalizing pool with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨target, transform, term⟩ := s
    have h := coupleOps_pool_apply decls pool target transform term
    simp only [List.foldlM_cons]
    cases hp : pool.apply target transform term with
    | error e =>
      rw [hp] at h
      rw [← h]
      rfl
    | ok next =>
      rw [hp] at h
      rw [← h]
      exact ih next

/-- `equations` with the last defining equation of `target` written for the whole
variable: a `replacement` of `target[i] ~ g` gives `target ~ expression` (esm-spec §10.3). -/
def wholeDefinition (target : String) (equations : List Equation) : List Equation :=
  let defines (equation : Equation) := writtenVariable equation.lhs == some (target, false)
  match equations.reverse.span (!defines ·) with
  | (after, last :: before) => before.reverse ++ { last with lhs := .str target } :: after.reverse
  | (_, []) => equations

def applyCouple (names : Std.HashSet String) (roots : List String) (time : String)
    (index : Nat) (flat : Flat) (entry : Json) : Except Failure Flat := do
  let systems ← (← readList entry "systems").mapM fun system => match system with
    | .str name => pure name
    | _ => throw (invalid s!"coupling[{index}].systems must name systems")
  let some connector := get entry "connector" | throw (invalid s!"coupling[{index}] has no connector")
  let updates ← readList connector "equations"
  let replaced := updates.filterMap fun update =>
    if (get update "transform" >>= string?) == some "replacement" then
      (get update "to" >>= string?).map fun target => (flat.merged.lookup target).getD target
    else none
  let equations := replaced.foldl (fun equations target => wholeDefinition target equations) flat.equations
  -- The rules run on the whole equation pool. A new definition goes last
  -- and is filed in its owner's slot afterwards (`appendInSlots`).
  let decls := Std.HashMap.ofList (flat.decls.map fun var => (var.name, var))
  let mut pool := Esm.Coupling.Couple.Pool.ofList (coupleOps decls)
    (equations.map Equation.toCouple)
  let merged := Std.HashMap.ofList flat.merged.reverse
  for (connectorEquation, j) in updates.zipIdx do
    let site := s!"coupling[{index}].connector.equations[{j}]"
    let some source := get connectorEquation "from" >>= string? | throw (invalid s!"{site} has no from")
    let some target := get connectorEquation "to" >>= string? | throw (invalid s!"{site} has no to")
    -- An undeclared `to` is refused by the transform's own rule (§4.7.2:
    -- "or simply an undefined name"), not as an unresolved reference.
    unless names.contains source do throw ⟨"unresolved_scoped_ref", s!"{site}: {source}"⟩
    let rename := fun name => merged[name]?.getD name
    let target := rename target
    if (flat.equations.any fun equation => derivativeTarget equation.lhs == some target) &&
        !(flat.equations.any fun equation => scalarTarget equation.lhs "D" == some target) then
      throw (unsupported s!"{site}: the tendency of {target} is written element by element")
    let expression ← mapExpr (qualifyScoped names time s!"{site}.expression" rename) .equation
      ((get connectorEquation "expression").getD (.str source))
    let transform ← match (get connectorEquation "transform" >>= string?).getD "additive" with
      | "additive" | "" => pure Esm.Coupling.Couple.Transform.additive
      | "multiplicative" => pure .multiplicative
      | "replacement" => pure .replacement
      | other => throw (invalid s!"{site} has an unknown connector transform {other}")
    match pool.apply target transform
        (expression, [.obj [("coupling", int index)]]) with
    | .ok updated => pool := updated
    | .error .additiveNoTendency => throw ⟨"couple_additive_no_tendency", target⟩
    | .error .multiplicativeNoTendency => throw ⟨"couple_multiplicative_no_tendency", target⟩
    | .error .replacementNotAlgebraic => throw ⟨"couple_replacement_not_algebraic", target⟩
  -- Every pool equation folds its right-hand side from its contributions, so
  -- reading one back changes only the equations a connector rewrote.
  let (original, added) := (pool.equations.toList.map Equation.ofCouple).splitAt flat.equations.length
  let ordered := appendInSlots roots original added
  let rule := s!"couple({" <-> ".intercalate systems})"
  return { flat with equations := ordered, couplingRules := flat.couplingRules ++ [(index, rule)] }

end Esm.Flattening
