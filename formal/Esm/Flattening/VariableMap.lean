import Esm.Flattening.Coupled

/-! `variable_map` (esm-spec §10.4, esm-libraries-spec §4.7.3). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- esm-libraries-spec §4.7.3: a data-fed source that declares no shape takes the
shape of the shaped target it replaces, and one that declares a shape has the
target's. An adopted shape is a declared one to the entries after it, so the
order of the entries does not matter. -/
def adoptShape (flat : Flat) (source : String) (target : Variable) : Except Failure Flat := do
  let axes := target.shape?.getD []
  let some var := flat.decls.find? (·.name == source) | return flat
  if axes.isEmpty || !isDataFed var then return flat
  if let some own := var.shape? then
    unless own == axes do
      throw ⟨"variable_map_shape_conflict", s!"{source} {own} -> {target.name} {axes}"⟩
    return flat
  let declaration := set var.declaration "shape" (.arr (axes.map .str))
  return { flat with decls := flat.decls.map fun var =>
    if var.name == source then { var with declaration } else var }

def applyVariableMap (names : Std.HashSet String) (rootRanks : Std.HashMap String Nat)
    (time : String) (index : Nat) (flat : Flat)
    (entry authored : Json) : Except Failure Flat := do
  let nonPointwise ← nonPointwise index entry
  let some authoredSource := get entry "from" >>= string? | throw (invalid s!"coupling[{index}] is missing from")
  let some authoredTarget := get entry "to" >>= string? | throw (invalid s!"coupling[{index}] is missing to")
  unless names.contains authoredSource && names.contains authoredTarget do
    throw ⟨"unresolved_scoped_ref", s!"coupling[{index}]: {authoredSource} -> {authoredTarget}"⟩
  let source := (flat.merged.lookup authoredSource).getD authoredSource
  let target := (flat.merged.lookup authoredTarget).getD authoredTarget
  let some targetVariable := flat.decls.find? (fun var => var.name == target && var.isParameter)
    | throw (unsupported s!"variable_map target {target} is not a live parameter")
  let factor := get entry "factor"
  -- §10.5: with a lifting that is not pointwise, the component reads a scalar.
  let scalarReads := if nonPointwise then (rootOf targetVariable.owner, source) :: flat.scalarReads
    else flat.scalarReads
  let transform := (get entry "transform").getD (.str "identity")
  -- A template can expand to a bare scoped reference. The authored object
  -- still denotes an expression transform and authors an observed equation.
  if let some (.obj _) := get authored "transform" then
    if factor.isSome then throw (invalid "an expression transform cannot carry a factor")
    let rename := fun name => (flat.merged.lookup name).getD name
    let body ← mapExpr (qualifyScoped names time s!"coupling[{index}].transform" rename) .equation transform
    unless references source body do
      throw ⟨"variable_map_transform_missing_from", s!"coupling[{index}]: {source}"⟩
    let body ← mapExpr (replaceNames flat.replacements) .equation body
    let declaration := ["update", "distribution", "default"].foldl remove targetVariable.declaration
    let declaration := set declaration "type" (.str "unknown")
    let decls := flat.decls.map fun var => if var.name == target then { var with declaration } else var
    -- The receiving component is the top-level one that contains the target, and
    -- the equation is its last (esm-libraries-spec §4.7.5 "Ordering").
    let receiver := rootOf targetVariable.owner
    let equation : Equation := ⟨receiver, receiver, .str target, body,
      [(body, [.obj [("coupling", int index)]])], none⟩
    let rank (slot : String) := rootRanks[slot]?.getD rootRanks.size
    let (before, after) := flat.equations.span fun old => rank (rootOf old.slot) ≤ rank receiver
    let equations := before ++ equation :: after
    let couplingRules :=
      flat.couplingRules ++ [(index, s!"variable_map({authoredSource} -> {authoredTarget}, transform=expression)")]
    return { flat with decls, equations, couplingRules, scalarReads := scalarReads }
  let .str transform := transform | throw (invalid "variable_map transform is not a name or expression")
  let scaled := ["additive", "multiplicative", "conversion_factor"].contains transform
  unless scaled || ["identity", "param_to_var"].contains transform do
    throw (unsupported s!"variable_map transform {transform}")
  if !scaled && factor.isSome then throw (invalid s!"{transform} cannot carry a factor")
  let factor := factor.getD (int 1)
  let .num _ := factor | throw (invalid "variable_map factor must be numeric")
  let unscaled := Esm.Rewrite.sameValue factor (int 1)
  let rule := s!"variable_map({authoredSource} -> {authoredTarget}, transform={transform})"
  let rule := if unscaled then rule else rule ++ s!" [factor={renderFactor factor}]"
  let flat := { flat with couplingRules := flat.couplingRules ++ [(index, rule)], scalarReads }
  if source == target && unscaled then return flat
  let body := (flat.replacements.lookup source).getD (.str source)
  if source != target && references target body then
    throw (invalid s!"variable_map forms a cycle at {target}")
  let replacement := if unscaled then body else op "*" [factor, body]
  let f := replaceNames [(target, replacement)]
  let flat ← if transform == "param_to_var" then adoptShape flat source targetVariable else pure flat
  let flat ← { flat with
    decls := flat.decls.filter fun var => source == target || var.name != target }.mapNames f
  let replacements ← flat.replacements.mapM fun (name, value) => do
    return (name, ← mapExpr f .value value)
  let replacements := if source == target then replacements else replacements ++ [(target, replacement)]
  return { flat with replacements }

end Esm.Flattening
