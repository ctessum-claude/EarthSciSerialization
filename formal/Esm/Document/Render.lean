import Esm.Float64.Shortest
import Esm.Document.Source.TypstDoc

/-! Canonical JSON text and numbers of a document (CONFORMANCE §5.5.3.1). -/

namespace Esm.Document

open Esm.F64.Decimal

/-- The canonical number a JSON number token `m × 10^-e` is, if finite. -/
def toJNum? (m : Int) (e : Nat) : Option JNum :=
  if m = 0 then some (.int 0)
  else if e = 0 ∧ -(2 ^ 63 : Int) ≤ m ∧ m < 2 ^ 63 then some (.int m)
  else
    let neg := decide (m < 0)
    match toBinary64 m.natAbs (10 ^ e) with
    | none => none
    | some (bm, bk) => some <|
      let z : Int := (if neg then -1 else 1) * (bm * 2 ^ bk.toNat : Nat)
      if 0 ≤ bk ∧ -(2 ^ 63 : Int) ≤ z ∧ z < 2 ^ 63 then .int z
      else if bk < 0 ∧ bm % 2 ^ (-bk).toNat = 0 then
        .int ((if neg then -1 else 1) * (bm / 2 ^ (-bk).toNat : Nat))
      else
        let (ds, e10) := shortest bm bk
        .dec neg ds e10

/-- Compact canonical JSON text. -/
partial def render : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => String.ofList (Number.print n)
  | .str s => String.ofList (Strings.quote false s)
  -- never reached: a document read back holds no math leaf (`Json.WF`)
  | .math s => String.ofList (Strings.quote false s)
  | .arr xs => "[" ++ ",".intercalate (xs.map render) ++ "]"
  | .obj kvs => "{" ++ ",".intercalate (kvs.map fun (k, v) =>
      String.ofList (Strings.quote false k) ++ ":" ++ render v) ++ "}"

/-- The document's renamed independent variable: `domain.independent_variable` when it is a
string other than `"t"`. -/
def independentVariable? : Json → Option String
  | .obj kvs =>
    match Math.look "domain" kvs with
    | some (.obj dkvs) =>
      match Math.look "independent_variable" dkvs with
      | some (.str v) => if v = "t" then none else some v
      | _ => none
    | _ => none
  | _ => none

end Esm.Document
