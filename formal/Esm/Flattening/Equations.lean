import Esm.Flattening.Components
import Esm.Flattening.Lift

/-! The equations of a flattened system, and who wrote each term (esm-libraries-spec §4.7.5, "Per-term provenance"). -/

namespace Esm.Flattening

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries Failure entries get remove set string?)

/-- One summand of a right-hand side and its authors (esm-libraries-spec
§4.7.5, "Per-term provenance"). -/
abbrev Contribution := Json × List Json

def isInt (value : Int) : Json → Bool
  | .num (.int z) => z == value
  | _ => false

/-- A sum that drops a literal-zero operand. -/
def plus (a b : Json) : Json :=
  if isInt 0 a then b else if isInt 0 b then a else op "+" [a, b]

/-- A product that drops a literal-one operand and folds a literal zero. -/
def times (a b : Json) : Json :=
  if isInt 1 a then b else if isInt 1 b then a
  else if isInt 0 a || isInt 0 b then .num (.int 0) else op "*" [a, b]

/-- The right-hand side a contribution list stands for: their left fold under `+`. -/
def foldTerms : List Contribution → Json
  | [] => .num (.int 0)
  | (first, _) :: rest => rest.foldl (fun sum (expr, _) => plus sum expr) first

/-- Every origin of `terms` then `extra`, deduplicated in first-appearance order. -/
def unionOrigins (terms : List Contribution) (extra : List Json) : List Json :=
  (terms.flatMap Prod.snd ++ extra).foldl
    (fun out origin => if out.any (Esm.Rewrite.sameValue origin) then out else out ++ [origin]) []

/-- The top-level component a component path belongs to (keys hold no `.`, Q-124). -/
def rootOf (path : String) : String := (path.splitOn ".").headD path

/-- Whether the component at `path` is the system `system` or a part of it. A
coupling entry may name a nested system by its dotted path (esm-spec §4.9.2). -/
def inSystem (system path : String) : Bool := path == system || path.startsWith (system ++ ".")

structure Equation where
  owner : String
  /-- The path of the component whose equation list it sits in, which decides
  what a later `operator_compose` sees (esm-libraries-spec §4.7.1 step 4). -/
  slot : String
  lhs : Json
  rhs : Json
  contributions : List Contribution
  /-- The grid a lift ranges the right-hand side over. The contributions are what
  is inside its `faq`. -/
  grid : Option Lift.Grid := none

/-- The variable an equation defines: its left-hand side's base name (§6.3.1). -/
def definitionTarget (equation : Equation) : Option String :=
  (writtenVariable equation.lhs).map Prod.fst

/-- The equation with a new contribution list and the right-hand side it folds to. -/
def Equation.withTerms (equation : Equation) (contributions : List Contribution) : Equation :=
  let body := foldTerms contributions
  { equation with rhs := (equation.grid.map (·.wrap body)).getD body, contributions }

/-- The conventional coordinate names of §4.9.1 clause (iii). -/
def conventionalCoordinates : List String := ["x", "y", "z", "lon", "lat", "lev"]

/-- Every name the document makes a coordinate (§4.9.1 clauses (i) and (ii)):
an `index_sets` key, or the value of a `dim` or `wrt` field anywhere. `t` and the
independent variable are time. -/
partial def axisNames : Json → List String
  | .obj fields => fields.flatMap fun (key, value) =>
      match key, value with
      | "dim", .str name | "wrt", .str name => [name]
      | _, value => axisNames value
  | .arr values => values.flatMap axisNames
  | _ => []

def documentCoordinates (document : Json) (time : String) : List String :=
  (((readEntries document "index_sets").toOption.getD []).map Prod.fst ++ axisNames document).filter
    fun name => name != time && name != "t"

def Equation.mentionsIc (equation : Equation) : Bool :=
  mentionsOp "ic" equation.lhs || mentionsOp "ic" equation.rhs

/-- §4.3: the loop symbols of an indexed left-hand side, `faq{k}(index(V, k)) ~ …`,
are bound over the right-hand side too, whatever the component declares. -/
def frameSymbols : Json → List String
  | lhs@(.obj fields) => if opName lhs == some "faq" then Esm.Rewrite.loopNames fields else []
  | _ => []

/-- Map every name of an equation. -/
def Equation.mapNames (f : NameMap) (equation : Equation) : Except Failure Equation := do
  let frame := frameSymbols equation.lhs
  if equation.mentionsIc then
    let side (isLhs : Bool) (expr : Json) : Except Failure Json :=
      if opName expr == some "ic" then mapEquationSide f isLhs expr
      else mapExpr f .initialization expr (if isLhs then [] else frame)
    let terms ← equation.contributions.mapM fun (expr, origins) => return (← side false expr, origins)
    return ({ equation with lhs := ← side true equation.lhs }).withTerms terms
  let bound := if opName equation.rhs == some "faq" then
      ((get equation.rhs "output_idx").map Esm.Rewrite.Imports.strings).getD []
    else []
  let lhs ← mapEquationSide f true equation.lhs bound
  let terms ← equation.contributions.mapM fun (expr, origins) =>
    return (← mapEquationSide f false expr frame, origins)
  return ({ equation with lhs }).withTerms terms

/-- §6.3.1: a string subscript on a left-hand side that names no declared variable
is bound there, or by the right-hand side of a bare-index definition. -/
partial def checkSubscripts (declared : String → Bool) (site : String) (bound : List String) :
    Json → Except Failure Unit
  | tree@(.obj fields) => do
    let inner := Esm.Rewrite.loopNames fields ++ bound
    let args := (arguments tree).getD []
    if opName tree == some "index" then
      for subscript in args.tail do
        if let .str name := subscript then
          unless inner.contains name || declared name do throw ⟨"unbound_index_symbol", s!"{site}: {name}"⟩
    args.forM (checkSubscripts declared site inner)
    if let some body := get tree "expr" then checkSubscripts declared site inner body
  | _ => pure ()

def Equation.encode (equation : Equation) : Json :=
  .obj [("lhs", equation.lhs), ("rhs", equation.rhs), ("source_system", .str equation.owner),
    ("contributions", .arr (equation.contributions.map fun (expr, origins) =>
      .obj [("expr", expr), ("origins", .arr origins)]))]

/-- A right-hand side as an expression that stands by itself (esm-libraries-spec
§4.7.5 step 2): one that reads an output symbol of an indexed left-hand side is
written out over that side's loops. -/
def inFrame (lhs rhs : Json) : Json :=
  let outputs := if opName lhs == some "faq" then
      ((get lhs "output_idx").map Esm.Rewrite.Imports.strings).getD []
    else []
  let read := referenceNames [] rhs
  if !outputs.any read.contains then rhs else
    let ranges := (entries lhs "ranges").filter fun (name, _) => outputs.contains name
    .obj [("op", .str "faq"), ("args", .arr []), ("output_idx", .arr (outputs.map .str)),
      ("expr", rhs), ("ranges", .obj ranges)]

/-- Read a component's equations in its scope. §4.9.1 clause (iii) (Q-128, Q-130):
an equation that mentions `ic`, on either side, also reads the conventional
coordinate names. -/
def readEquations (names : Esm.Flatten.Registry) (component : Component) :
    Except Failure (List Equation) := do
  let owner := component.owner
  let initial := { names with
    coordinate := fun name => names.coordinate name || (conventionalCoordinates.contains name && name != names.time) }
  let locals := Std.HashSet.ofList (component.decls.map Prod.fst)
  component.payload.equations.mapM fun equation => do
    let some lhs := get equation "lhs" | throw (invalid s!"{owner}: missing equation lhs")
    let some rhs := get equation "rhs" | throw (invalid s!"{owner}: missing equation rhs")
    -- A left-hand side is a value only in `rhs ~ ic(x)`.
    let lhs := if opName rhs == some "ic" then lhs else Esm.Rewrite.appliedName lhs
    let equation : Equation :=
      ⟨owner, owner, lhs, rhs, [(rhs, [.obj [("component", .str owner)]])], none⟩
    unless equation.mentionsIc do
      let outputs := if opName rhs == some "faq" && opName lhs == some "index" then
          ((get rhs "output_idx").map Esm.Rewrite.Imports.strings).getD []
        else []
      checkSubscripts (fun name => name.contains '.' || locals.contains name) owner outputs lhs
    let equation ← equation.mapNames (qualify (if equation.mentionsIc then initial else names) component.path)
    return equation.withTerms (equation.contributions.map fun (expr, origins) => (inFrame equation.lhs expr, origins))

end Esm.Flattening
