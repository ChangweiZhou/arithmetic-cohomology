import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image

/-!
# The concrete collapse quotient in IUT III, Remark 3.9.5(v)

This file formalizes the set-theoretic operation described in the paper, not
the multiradial algorithm. It collapses every member of a chosen subset to one
class and leaves the complement unchanged. The membership-reflection theorem
below is the elementary final step available once a *pointed* comparison in
this quotient has been supplied.

No theorem about actual IUT prime-strips or their closed-loop compatibility is
assumed globally or proved here. In particular, `pilot_class_iff_bound` is an
equivalence identifying an obligation, not a proof of its left-hand side.
-/

namespace IutPaperRoute

universe u

def collapseSetoid {E : Type u} (S : Set E) : Setoid E where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | ⟨hx, hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    trans := by
      intro x y z hxy hyz
      rcases hxy with rfl | ⟨hx, hy⟩
      · exact hyz
      rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩ }

abbrev Collapse {E : Type u} (S : Set E) := Quotient (collapseSetoid S)

def classOf {E : Type u} (S : Set E) (x : E) : Collapse S :=
  Quotient.mk (collapseSetoid S) x

theorem classOf_eq_iff {E : Type u} (S : Set E) (x y : E) :
    classOf S x = classOf S y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) :=
  Quotient.eq

/-- The fibre over the collapsed class is exactly the original subset. -/
theorem collapsed_fibre_iff {E : Type u} {S : Set E} {s x : E} (hs : s ∈ S) :
    classOf S x = classOf S s ↔ x ∈ S := by
  rw [classOf_eq_iff]
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hs
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, hs⟩

/-- Every nonempty possible region inside the hull maps to its collapsed class. -/
theorem image_eq_collapsed_singleton_iff {E : Type u} {S A : Set E}
    {s : E} (hs : s ∈ S) (hA : A.Nonempty) :
    classOf S '' A = {classOf S s} ↔ A ⊆ S := by
  constructor
  · intro h x hx
    have hx' : classOf S x ∈ classOf S '' A := ⟨x, hx, rfl⟩
    rw [h, Set.mem_singleton_iff] at hx'
    exact (collapsed_fibre_iff hs).mp hx'
  · intro h
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr ((collapsed_fibre_iff hs).mpr (h hx))
    · intro hz
      obtain ⟨x, hx⟩ := hA
      have hz' := Set.mem_singleton_iff.mp hz
      exact ⟨x, hx, ((collapsed_fibre_iff hs).mpr (h hx)).trans hz'.symm⟩

/-- Ordinary images of empty sets remain empty. The paper's *formal* empty
intersections therefore need an additional categorical construction; they must
not be silently represented by the ordinary empty subset in this lemma. -/
theorem actual_empty_image {E : Type u} (S : Set E) :
    classOf S '' (∅ : Set E) = ∅ := Set.image_empty _

def degreeClass (bound degree : ℝ) : Collapse (Set.Iic bound) :=
  classOf (Set.Iic bound) degree

/-- The exact scalar obligation at the end of the pointed quotient argument. -/
theorem pilot_class_iff_bound (bound qDegree : ℝ) :
    degreeClass bound qDegree = degreeClass bound bound ↔ qDegree ≤ bound :=
  collapsed_fibre_iff (Set.mem_Iic.mpr le_rfl)

/-- This is the conditional final inference, not an upstream closed-loop proof. -/
theorem comparison_of_pointed_quotient (bound qDegree : ℝ)
    (hpointed : degreeClass bound qDegree = degreeClass bound bound) :
    qDegree ≤ bound :=
  (pilot_class_iff_bound bound qDegree).mp hpointed

/-- Normalized positive tensor powers do not change the comparison. -/
theorem positive_tensor_power_iff (M qDegree bound : ℝ) (hM : 0 < M) :
    M * qDegree ≤ M * bound ↔ qDegree ≤ bound :=
  mul_le_mul_iff_right₀ hM

end IutPaperRoute
