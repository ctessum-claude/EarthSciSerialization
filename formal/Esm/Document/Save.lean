import Esm.Validity.Versions

/-! Saving a loaded document (esm-spec §4.7 "Save-time version floors", §9.6.4 rule 5).

A binding writes a document it loaded as the same document: every field, with an equal
value, except for the rewrites that loading requires. This file states the version the
saved document declares, which depends on what the mounts brought into it. A binding may
also leave out an empty collection or a value that is the schema's default. The reference
writes them as authored. -/

namespace Esm.Document.Save

private def look (key : String) : Json → Option Json
  | .obj entries => (entries.find? (·.1 == key)).map Prod.snd
  | _ => none

/-- Whether a component, or the document itself, holds a block of definitions. -/
def hasDefinitions (node : Json) : Bool :=
  (look "operators" node).any (fun | .obj _ => true | _ => false) &&
    ["variables", "species", "metadata"].any fun key => (look key node).isSome

/-- The version that each construct needs which loading can bring into a document of an
earlier version: what a mount brings in (`Esm.Validity.gates`), and the present name of the
blocks of definitions (§9.6.5). -/
def floors : List Esm.Validity.Gate :=
  Esm.Validity.gates ++ [⟨(2, 4), "", Esm.Validity.firstPlace hasDefinitions⟩]

/-- The later of two versions. -/
def later (a b : Nat × Nat) : Nat × Nat := if Version.older a b then b else a

/-- The version to declare: the document's own, or the highest floor of what it holds. -/
def version (declared : Nat × Nat) (constructs : List ((Nat × Nat) × Bool)) : Nat × Nat :=
  constructs.foldl (fun version (floor, present) => if present then later version floor else version) declared

theorem later_ge_left (a b : Nat × Nat) : a.1 < (later a b).1 ∨ (a.1 = (later a b).1 ∧ a.2 ≤ (later a b).2) := by
  unfold later Version.older; split <;> simp_all; omega

theorem later_ge_right (a b : Nat × Nat) : b.1 < (later a b).1 ∨ (b.1 = (later a b).1 ∧ b.2 ≤ (later a b).2) := by
  unfold later Version.older; split <;> simp_all; omega

/-- A version is at least another. -/
def AtLeast (a b : Nat × Nat) : Prop := b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2)

theorem AtLeast.trans {a b c : Nat × Nat} (ab : AtLeast a b) (bc : AtLeast b c) : AtLeast a c := by
  unfold AtLeast at *; omega

/-- Saving never lowers the declared version. -/
theorem version_ge_declared (declared : Nat × Nat) (constructs : List ((Nat × Nat) × Bool)) :
    AtLeast (version declared constructs) declared := by
  unfold version
  induction constructs generalizing declared with
  | nil => exact .inr ⟨rfl, Nat.le_refl _⟩
  | cons head rest ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split
    · exact later_ge_left _ _
    · exact .inr ⟨rfl, Nat.le_refl _⟩

/-- The saved document declares at least the floor of every construct it holds. -/
theorem version_ge_floor (declared : Nat × Nat) (constructs : List ((Nat × Nat) × Bool))
    (floor : Nat × Nat) (present : (floor, true) ∈ constructs) :
    AtLeast (version declared constructs) floor := by
  unfold version
  induction constructs generalizing declared with
  | nil => cases present
  | cons head rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 present with rfl | member
    · exact (version_ge_declared _ rest).trans (later_ge_right _ _)
    · exact ih _ member

/-- The declared version is the larger of the document's own and the floors that apply: it
is at least each of them, and it is one of them. -/
theorem version_largest (declared : Nat × Nat) (constructs : List ((Nat × Nat) × Bool)) :
    AtLeast (version declared constructs) declared ∧
      (∀ floor, (floor, true) ∈ constructs → AtLeast (version declared constructs) floor) ∧
      (version declared constructs = declared ∨ (version declared constructs, true) ∈ constructs) := by
  refine ⟨version_ge_declared _ _, fun floor => version_ge_floor _ _ floor, ?_⟩
  unfold version
  induction constructs generalizing declared with
  | nil => exact .inl rfl
  | cons head rest ih =>
    obtain ⟨floor, present⟩ := head
    simp only [List.foldl_cons]
    rcases ih (if present then later declared floor else declared) with same | member
    · rw [same]
      cases present with
      | false => exact .inl rfl
      | true =>
        simp only [ite_true, later]
        split
        · exact .inr (List.mem_cons_self ..)
        · exact .inl rfl
    · exact .inr (List.mem_cons_of_mem _ member)

/-- Declare the version the document needs. One that declares none that can be read is
left as it is. -/
def raiseVersion (document : Json) : Json :=
  match document, Version.declared document with
  | .obj entries, some declared =>
    let raised := version declared (floors.map fun floor => (floor.since, (floor.place document).isSome))
    if raised == declared then document
    else .obj (entries.map fun (key, value) =>
      (key, if key == "esm" then .str s!"{raised.1}.{raised.2}.0" else value))
  | _, _ => document

end Esm.Document.Save
