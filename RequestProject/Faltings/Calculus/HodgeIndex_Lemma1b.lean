module

/-
  HodgeIndex_Lemma1b.lean — consequences of the §5 identity:
  negative semi-definiteness, bilinearity API for fibPair, and the
  integer-coefficient comparison lemma used in Theorem 4c.
-/

public import RequestProject.Faltings.Calculus.HodgeIndex_Lemma1

namespace FaltingsCalculus

open Finset

variable {r : ℕ} (F : FibrePairing r)

/-- Theorem 4a, first half: NSD on the span of the fibre components. -/
public theorem quadForm_nonpos (b : Fin r → ℝ) : quadForm F.M b ≤ 0 := by
  rw [quadForm_eq_neg_half F b]
  have h : 0 ≤ ∑ j, ∑ k, (b j - b k) ^ 2 * F.M j k := by
    apply Finset.sum_nonneg; intro j _
    apply Finset.sum_nonneg; intro k _
    exact diffTerm_nonneg F b j k
  linarith

/-- Polarized form is NSD. -/
public theorem fibPair_nonpos (b : Fin r → ℝ) : fibPair F.M b b ≤ 0 := by
  rw [fibPair_self]; exact quadForm_nonpos F b

public theorem fibPair_add_left (b₁ b₂ c : Fin r → ℝ) :
    fibPair F.M (b₁ + b₂) c = fibPair F.M b₁ c + fibPair F.M b₂ c := by
  unfold fibPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  ring

public theorem fibPair_smul_left (t : ℝ) (b c : Fin r → ℝ) :
    fibPair F.M (t • b) c = t * fibPair F.M b c := by
  unfold fibPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

public theorem fibPair_zero_left (c : Fin r → ℝ) : fibPair F.M 0 c = 0 := by
  unfold fibPair
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  simp

/-- A quadratic polynomial over ℝ vanishing at all integers has zero
quadratic coefficient (used for Theorem 4c's derivation from RR). -/
public theorem quad_coeff_zero {A L C : ℝ}
    (h : ∀ n : ℤ, A * (n : ℝ) ^ 2 + L * (n : ℝ) + C = 0) : A = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num at h0 h1 h2
  linarith

end FaltingsCalculus
