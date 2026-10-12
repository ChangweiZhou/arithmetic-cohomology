module

public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic.FieldSimp

/-!
# Actual square-lattice Poisson identity and sharp dimensional heat growth

UNCOMPILED CANDIDATE. This specializes the proved one-dimensional Gaussian
Poisson formula and the existing absolutely convergent finite-lattice product.
It supplies an actual two-dimensional reciprocal-time bound, not an assumed
heat expansion or geometric trace identification.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Poisson summation in the exact zero-shift convention already used here. -/
theorem zeroShiftGaussian_poisson (s : ℝ) (hs : 0 < s) :
    (∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + 0) ^ 2 * s)) =
      (1 / Real.sqrt s) *
        ∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + 0) ^ 2 * (1 / s)) := by
  have h := Real.tsum_exp_neg_mul_int_sq hs
  rw [← Real.sqrt_eq_rpow] at h
  calc
    _ = ∑' m : ℤ, Real.exp (-Real.pi * s * (m : ℝ) ^ 2) := by
      apply tsum_congr
      intro m
      congr 1
      ring
    _ = (1 / Real.sqrt s) * ∑' m : ℤ, Real.exp (-Real.pi / s * (m : ℝ) ^ 2) := h
    _ = _ := by
      congr 1
      apply tsum_congr
      intro m
      congr 1
      ring

/-- Exact Poisson reciprocity for the actual square integer lattice. -/
theorem finiteLatticeGaussian_two_poisson (s : ℝ) (hs : 0 < s) :
    (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) s m) =
      (1 / s) * ∑' m : Fin 2 → ℤ,
        finiteLatticeGaussian 2 (fun _ => 0) (1 / s) m := by
  rw [finiteLatticeGaussian_tsum_product 2 _ s hs,
    finiteLatticeGaussian_tsum_product 2 _ (1 / s) (one_div_pos.mpr hs)]
  simp only [Fin.prod_univ_two]
  rw [zeroShiftGaussian_poisson s hs]
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [← sq, mul_pow, one_div_pow, hsq]
  ring

/-- Increasing the Gaussian time decreases the actual lattice sum. -/
theorem finiteLatticeGaussian_zero_antitone (g : ℕ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    (∑' m : Fin g → ℤ, finiteLatticeGaussian g (fun _ => 0) t m) ≤
      ∑' m : Fin g → ℤ, finiteLatticeGaussian g (fun _ => 0) s m := by
  apply (finiteLatticeGaussian_summable g _ t (hs.trans_le hst)).tsum_le_tsum _
    (finiteLatticeGaussian_summable g _ s hs)
  intro m
  unfold finiteLatticeGaussian
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left hst
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The correct two-dimensional reciprocal-time growth, with explicit constant. -/
theorem finiteLatticeGaussian_two_smallTime (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) s m) ≤
      (2 / (1 - Real.exp (-Real.pi))) ^ 2 / s := by
  rw [finiteLatticeGaussian_two_poisson s hs]
  have hi : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by simpa using hs1)
  have hmono := finiteLatticeGaussian_zero_antitone 2 (s := 1) (by norm_num) hi
  have hb := finiteLatticeGaussian_tsum_uniform 2 (fun _ => 0) 1 (by norm_num)
  have h : (∑' m : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) (1 / s) m) ≤
      (2 / (1 - Real.exp (-Real.pi))) ^ 2 := by
    exact hmono.trans (by simpa using hb)
  calc
    _ ≤ (1 / s) * (2 / (1 - Real.exp (-Real.pi))) ^ 2 :=
      mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hs.le)
    _ = _ := by ring

end ArithCoh.Jorgenson.ForwardThetaGaussian
