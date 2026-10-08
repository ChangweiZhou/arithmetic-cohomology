import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Arbitrary weights in the corrected root RR ledger

The scalar cancellation uses every individual RR equality. It does not
construct coefficient sheaves, Quillen metrics or their RR comparisons.
Nonuniform weights do not in general descend: invariance under a transitive
permutation action forces them to be constant.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.Genus3FromExamples

variable {I : Type*} [Fintype I]

def weightedCorrection (weight q V error : I → ℝ)
    (q₂ k targetError : ℝ) : ℝ :=
  q₂ + ∑ i, weight i * q i - (1/2 : ℝ) * ∑ i, weight i * V i -
    (targetError + ∑ i, weight i * error i)/12 -
    (1 + ∑ i, weight i)*k/12

theorem weighted_RR (weight q V error : I → ℝ)
    (q₂ W D k targetError : ℝ)
    (htarget : 12*q₂ = 13*W+D+k+targetError)
    (hroot : ∀ i, 12*q i = W+D+6*V i+k+error i) :
    12*weightedCorrection weight q V error q₂ k targetError =
      (13 + ∑ i, weight i)*W + (1 + ∑ i, weight i)*D := by
  have hsum : 12 * (∑ i, weight i*q i) =
      (∑ i, weight i)*W + (∑ i, weight i)*D +
      6*(∑ i, weight i*V i) + (∑ i, weight i)*k +
      ∑ i, weight i*error i := by
    calc
      _ = ∑ i, weight i * (12*q i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, weight i * (W+D+6*V i+k+error i) := by
        simp_rw [hroot]
      _ = _ := by
        have hmul : ∀ i, weight i * (6*V i) = 6*(weight i*V i) := by
          intro i
          ring
        simp_rw [mul_add, hmul]
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
  unfold weightedCorrection
  linarith

theorem weight_minus_six_RR (weight q V error : I → ℝ)
    (q₂ W D k targetError : ℝ) (hweight : ∑ i, weight i = -6)
    (htarget : 12*q₂ = 13*W+D+k+targetError)
    (hroot : ∀ i, 12*q i = W+D+6*V i+k+error i) :
    12*weightedCorrection weight q V error q₂ k targetError = 7*W-5*D := by
  have h := weighted_RR weight q V error q₂ W D k targetError htarget hroot
  rw [hweight] at h
  linarith

/-- Redistributing weights of total `-6` cannot change the corrected scalar
budget. This equality does not say the two determinant lines descend. -/
theorem weight_distribution_independent (weight weight' q V error : I → ℝ)
    (q₂ W D k targetError : ℝ)
    (hw : ∑ i, weight i = -6) (hw' : ∑ i, weight' i = -6)
    (htarget : 12*q₂ = 13*W+D+k+targetError)
    (hroot : ∀ i, 12*q i = W+D+6*V i+k+error i) :
    weightedCorrection weight q V error q₂ k targetError =
      weightedCorrection weight' q V error q₂ k targetError := by
  have h := weight_minus_six_RR weight q V error q₂ W D k targetError hw htarget hroot
  have h' := weight_minus_six_RR weight' q V error q₂ W D k targetError hw' htarget hroot
  linarith

omit [Fintype I] in
theorem transitive_invariant_weights_constant {A : Type*}
    (weight : I → A) (permutations : Set (Equiv.Perm I))
    (htrans : ∀ i j, ∃ σ ∈ permutations, σ i = j)
    (hinvariant : ∀ σ ∈ permutations, ∀ i, weight (σ i) = weight i) :
    ∀ i j, weight i = weight j := by
  intro i j
  obtain ⟨σ, hσ, hij⟩ := htrans i j
  rw [← hij]
  exact (hinvariant σ hσ i).symm

end ArithCoh.Parshin.Genus3FromExamples
