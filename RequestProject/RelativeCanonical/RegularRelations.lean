module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

/-! The elementary induction step for conormal freeness of regular equations.
A new equation is regular modulo the preceding ideal. Its syzygy coefficient
therefore belongs to that ideal; eliminating it reduces to the preceding list. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.RelativeCanonical
variable {B ι : Type*} [CommRing B] [Fintype ι]

/-- The coefficient consequence of Koszul exactness, without assuming a basis. -/
def RelationsInIdeal (f : ι → B) : Prop :=
  ∀ a : ι → B, (∑ j, a j * f j) = 0 → ∀ j, a j ∈ Ideal.span (Set.range f)

/-- Adjoining an equation regular modulo the preceding ideal preserves the
required coefficient statement for relations. -/
theorem relations_adjoin (f : ι → B) (hrel : RelationsInIdeal f) (x : B)
    (hx : ∀ b : B, b * x ∈ Ideal.span (Set.range f) → b ∈ Ideal.span (Set.range f))
    (a : ι → B) (b : B) (hab : (∑ j, a j * f j) + b*x = 0) :
    b ∈ Ideal.span (Set.range f) ∧
      ∀ j, a j ∈ Ideal.span (Set.range f) ⊔ Ideal.span {x} := by
  classical
  let I : Ideal B := Ideal.span (Set.range f)
  have hsum : (∑ j, a j * f j) ∈ I := by
    apply Submodule.sum_mem
    intro j _
    exact Ideal.mul_mem_left I (a j) (Ideal.subset_span ⟨j, rfl⟩)
  have hb : b ∈ I := by
    apply hx
    have heq : b*x = -(∑ j, a j*f j) := eq_neg_of_add_eq_zero_right hab
    rw [heq]
    exact I.neg_mem hsum
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hb
  have hc' : ∑ j, c j * f j = b := by simpa [smul_eq_mul] using hc
  have hnew : (∑ j, (a j + c j*x) * f j) = 0 := by
    calc
      (∑ j, (a j + c j*x) * f j) = (∑ j, a j*f j) + (∑ j, c j*f j)*x := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hc']; exact hab
  refine ⟨hb, fun j => ?_⟩
  have hj : a j + c j*x ∈ I := hrel _ hnew j
  have hxj : c j*x ∈ Ideal.span ({x} : Set B) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have ht : (a j + c j*x) - c j*x ∈ I ⊔ Ideal.span ({x} : Set B) :=
    Ideal.sub_mem _ ((show I ≤ I ⊔ Ideal.span ({x} : Set B) from le_sup_left) hj) ((show Ideal.span ({x} : Set B) ≤ I ⊔ Ideal.span ({x} : Set B) from le_sup_right) hxj)
  simpa using ht

/-- The ideal-membership criterion is exactly regularity on the quotient module. -/
theorem quotient_regular_iff (I : Ideal B) (x : B) :
    IsSMulRegular (B ⧸ I) x ↔ ∀ b : B, b*x ∈ I → b ∈ I := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h
    change Ideal.Quotient.mk I (x*b) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mul_comm] using hb
  · intro h b hb
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply h
    have hh : Ideal.Quotient.mk I (x*b) = 0 := hb
    simpa [mul_comm] using (Ideal.Quotient.eq_zero_iff_mem.mp hh)

/-- Successive regularity stated directly in coordinate ideals. -/
def RegularEquationFamily : (n : ℕ) → (Fin n → B) → Prop
  | 0, _ => True
  | n+1, f => RegularEquationFamily n (fun j => f j.castSucc) ∧
      ∀ b : B, b * f (Fin.last n) ∈ Ideal.span (Set.range fun j : Fin n => f j.castSucc) →
        b ∈ Ideal.span (Set.range fun j : Fin n => f j.castSucc)

lemma span_range_succ {n : ℕ} (f : Fin (n+1) → B) :
    Ideal.span (Set.range f) =
      Ideal.span (Set.range fun j : Fin n => f j.castSucc) ⊔
        Ideal.span {f (Fin.last n)} := by
  rw [← Ideal.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact Fin.lastCases (Or.inr (Set.mem_singleton _))
      (fun k => Or.inl ⟨k, rfl⟩) j
  · rintro (⟨j, rfl⟩ | hj)
    · exact ⟨j.castSucc, rfl⟩
    · exact ⟨Fin.last n, (Set.mem_singleton_iff.mp hj).symm⟩

/-- Every relation among a regular family has all coefficients in its ideal. -/
theorem regularEquationFamily_relations {n : ℕ} (f : Fin n → B)
    (hf : RegularEquationFamily n f) : RelationsInIdeal f := by
  induction n with
  | zero => intro a ha j; exact Fin.elim0 j
  | succ n ih =>
    intro a ha
    have hp := ih (fun j => f j.castSucc) hf.1
    have hs : (∑ j : Fin n, a j.castSucc * f j.castSucc) +
        a (Fin.last n) * f (Fin.last n) = 0 := by
      simpa only [Fin.sum_univ_castSucc] using ha
    obtain ⟨hlast, hfirst⟩ := relations_adjoin
      (fun j : Fin n => f j.castSucc) hp (f (Fin.last n)) hf.2
      (fun j => a j.castSucc) (a (Fin.last n)) hs
    intro j
    rw [span_range_succ]
    exact Fin.lastCases ((show Ideal.span (Set.range fun j : Fin n => f j.castSucc) ≤ _ from le_sup_left) hlast) hfirst j

end ArithCoh.RelativeCanonical
