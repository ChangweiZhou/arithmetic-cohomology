module

/-
  HodgeIndex_Lemma1.lean — the §5 computation for Theorem 4a.

  From the paper (p.408): with F_v = Σ a_j C_j and (C_j, F_v) = 0,
  (Σ b_j a_j C_j, Σ b_j a_j C_j) = −(1/2)·Σ_{j,k} (b_j − b_k)²(a_jC_j, a_kC_k).
  Since (a_jC_j, a_kC_k) ≥ 0 for j ≠ k, the form is negative semi-definite.

  Formalized for the abstract matrix M j k = (a_j C_j, a_k C_k):
  symmetric, zero row sums, non-negative off-diagonal.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Defs

namespace FaltingsCalculus

open Finset

variable {r : ℕ} (F : FibrePairing r)

/-- The paper's key identity: the quadratic form equals −1/2 times the
weighted sum of squared differences. -/
public theorem quadForm_eq_neg_half (b : Fin r → ℝ) :
    quadForm F.M b
      = -(1 / 2) * ∑ j, ∑ k, (b j - b k) ^ 2 * F.M j k := by
  have e1 : ∑ j, ∑ k, (b j ^ 2 * F.M j k) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, F.rowSum j, mul_zero]
  have hcol : ∀ k : Fin r, ∑ j, F.M j k = 0 := fun k => by
    have h : ∑ j, F.M j k = ∑ j, F.M k j :=
      Finset.sum_congr rfl (fun j _ => F.symm j k)
    rw [h, F.rowSum k]
  have e3 : ∑ j, ∑ k, (b k ^ 2 * F.M j k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, hcol k, mul_zero]
  have expand : ∑ j, ∑ k, (b j - b k) ^ 2 * F.M j k
      = -2 * quadForm F.M b := by
    have step : ∀ j k : Fin r,
        (b j - b k) ^ 2 * F.M j k
          = (b j ^ 2 * F.M j k) + (b k ^ 2 * F.M j k)
            - 2 * (b j * b k * F.M j k) := fun j k => by ring
    have h2mul : (∑ j, ∑ k, 2 * (b j * b k * F.M j k))
        = 2 * (∑ j, ∑ k, b j * b k * F.M j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    calc ∑ j, ∑ k, (b j - b k) ^ 2 * F.M j k
        = ∑ j, ∑ k, ((b j ^ 2 * F.M j k) + (b k ^ 2 * F.M j k)
            - 2 * (b j * b k * F.M j k)) :=
          Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => step j k
      _ = (∑ j, ∑ k, b j ^ 2 * F.M j k)
            + (∑ j, ∑ k, b k ^ 2 * F.M j k)
            - 2 * (∑ j, ∑ k, b j * b k * F.M j k) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [h2mul]
      _ = -2 * quadForm F.M b := by
          rw [e1, e3, zero_add, zero_sub]
          unfold quadForm fibPair
          ring
  linarith [expand]

/-- Each summand in the difference form is non-negative. -/
public theorem diffTerm_nonneg (b : Fin r → ℝ) (j k : Fin r) :
    0 ≤ (b j - b k) ^ 2 * F.M j k := by
  by_cases hjk : j = k
  · subst hjk; simp
  · exact mul_nonneg (sq_nonneg _) (F.offDiag_nonneg j k hjk)

end FaltingsCalculus
