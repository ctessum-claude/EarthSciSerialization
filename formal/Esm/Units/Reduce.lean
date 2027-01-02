import Esm.Units.Laws

/-! # A unit in reduced form

Products append the factors of their scales (`Esm.Units.Scale`), so the list grows with
the expression. `U.reduce` writes each base once. It is the same unit (`reduce_agree`),
so a checker may use it after every step. -/

namespace Esm.Units

/-- A scale times `b ^ e`, with `b` written once. -/
def Scale.insert (b : Base) (e : ℚ) : Scale → Scale
  | [] => [(b, e)]
  | (c, f) :: rest => if c = b then (c, f + e) :: rest else (c, f) :: Scale.insert b e rest

/-- A scale with each base written once. -/
def Scale.collect : Scale → Scale
  | [] => []
  | (b, e) :: rest => Scale.insert b e (Scale.collect rest)

theorem Scale.exp_insert (b : Base) (e : ℚ) (s : Scale) (x : Base) :
    Scale.exp (Scale.insert b e s) x = (if b = x then e else 0) + Scale.exp s x := by
  induction s with
  | nil => simp [Scale.insert]
  | cons head rest ih =>
    obtain ⟨c, f⟩ := head
    unfold Scale.insert
    split
    · subst_vars; simp only [Scale.exp_cons]; split_ifs <;> ring
    · simp only [Scale.exp_cons, ih]; ring

theorem Scale.exp_collect (s : Scale) : Scale.exp (Scale.collect s) = Scale.exp s := by
  induction s with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨b, e⟩ := head
    funext x
    simp [Scale.collect, Scale.exp_insert, ih]

/-- The eight exponents of a dimension, as data. -/
structure Exponents where
  (m kg s mol K A cd rad : ℚ)

def Dim.exponents (d : Dim) : Exponents :=
  ⟨d .m, d .kg, d .s, d .mol, d .K, d .A, d .cd, d .rad⟩

def Exponents.dim (e : Exponents) : Dim
  | .m => e.m | .kg => e.kg | .s => e.s | .mol => e.mol
  | .K => e.K | .A => e.A | .cd => e.cd | .rad => e.rad

theorem Dim.exponents_dim (d : Dim) : d.exponents.dim = d := by
  funext axis; cases axis <;> rfl

/-- The same unit, with its exponents computed and each base of its scale written once. -/
def U.reduce (u : U) : U :=
  let exponents := u.dim.exponents
  ⟨fun axis => exponents.dim axis, u.scale.collect⟩

/-- **Reducing a unit does not change it.** -/
theorem U.reduce_agree (u : U) : u.reduce.Agree u :=
  Prod.ext (Dim.exponents_dim u.dim) (Scale.exp_collect u.scale)

end Esm.Units
