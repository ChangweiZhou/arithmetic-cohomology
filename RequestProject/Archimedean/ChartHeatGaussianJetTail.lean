module

public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gaussian-polynomial tails used to remove nonradial cutoffs from the
actual diagonal jets. The degree-one exponential estimate retains the
positive ε power needed after the linear coefficient's ε⁻¹ factor. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem chartHeatGaussianPolynomial_tail_pointwise {a L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (N : ℕ) {r : ℂ} (hr : L ≤ ‖r‖) :
    (1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2) ≤
      Real.exp (-(a / 2) * L ^ 2) *
        ((1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)) := by
  have hsq : L ^ 2 ≤ ‖r‖ ^ 2 := pow_le_pow_left₀ hL hr 2
  have hE : Real.exp (-(a / 2) * ‖r‖ ^ 2) ≤ Real.exp (-(a / 2) * L ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (by linarith))
  have he : -a * ‖r‖ ^ 2 = -(a / 2) * ‖r‖ ^ 2 + -(a / 2) * ‖r‖ ^ 2 := by ring
  rw [he, Real.exp_add]
  calc
    _ = Real.exp (-(a / 2) * ‖r‖ ^ 2) *
        ((1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (by positivity)

/-- A genuine absolutely convergent off-disk polynomial-Gaussian integral,
with its explicit exponentially small bound. -/
theorem integral_chartHeatGaussianPolynomial_tail_le {a L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L) (N : ℕ) :
    (∫ r : ℂ in {r | L ≤ ‖r‖}, (1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2)) ≤
      Real.exp (-(a / 2) * L ^ 2) *
        (chartHeatGaussianPolynomialConstant (a / 2) N * (2 * Real.pi / (a / 2))) := by
  have hh : 0 < a / 2 := by positivity
  have hs : MeasurableSet {r : ℂ | L ≤ ‖r‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hf := integrable_chartHeatGaussian_one_add_norm_pow ha N
  have hg := integrable_chartHeatGaussian_one_add_norm_pow hh N
  have hm := hg.const_mul (Real.exp (-(a / 2) * L ^ 2))
  calc
    _ ≤ ∫ r : ℂ in {r | L ≤ ‖r‖}, Real.exp (-(a / 2) * L ^ 2) *
        ((1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)) :=
      integral_mono_ae hf.integrableOn hm.integrableOn
        (ae_restrict_of_forall_mem hs (fun r hr => chartHeatGaussianPolynomial_tail_pointwise ha hL N hr))
    _ ≤ ∫ r : ℂ, Real.exp (-(a / 2) * L ^ 2) *
        ((1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)) :=
      setIntegral_le_integral hm (Filter.Eventually.of_forall (fun r => by positivity))
    _ = Real.exp (-(a / 2) * L ^ 2) *
        (∫ r : ℂ, (1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_chartHeatGaussian_one_add_norm_pow_le hh N) (Real.exp_nonneg _)

/-- The endpoint-normalized spatial scale never enlarges the displacement. -/
theorem chartHeatNormalizedSpatialScale_le_one (v : ℝ) :
    Real.sqrt (v * (1 - v)) ≤ 1 := by
  apply (Real.sqrt_le_left zero_le_one).mpr
  nlinarith [sq_nonneg (v - 1 / 2)]

/-- The elementary degree-one exponential estimate, without discarding ε². -/
theorem chartHeatGaussianJetTail_exp_le_square {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) :
    Real.exp (-(b / ε ^ 2)) ≤ ε ^ 2 / b := by
  have h : (ε ^ 2)⁻¹ * Real.exp (-b * (ε ^ 2)⁻¹) ≤ 1 / b := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using
      real_pow_mul_exp_neg_le_factorial_div 1 hb (inv_nonneg.mpr (sq_nonneg ε))
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg ε)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul] at hm
  simpa only [div_eq_mul_inv, neg_mul, one_mul] using hm

/-- The removed linear jet is O(ε), despite its explicit ε⁻¹ coefficient. -/
theorem chartHeatGaussianJetTail_inv_scale_le {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) :
    ε⁻¹ * Real.exp (-(b / ε ^ 2)) ≤ ε / b := by
  calc
    _ ≤ ε⁻¹ * (ε ^ 2 / b) := mul_le_mul_of_nonneg_left
      (chartHeatGaussianJetTail_exp_le_square hb hε) (inv_nonneg.mpr hε.le)
    _ = _ := by field_simp [hε.ne']

end ArithCoh.Archimedean
