module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Fresh reconstruction from Mathlib: actual planar polynomial-Gaussian
integrability and an explicit bound. This source has no inherited receipt. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem real_pow_mul_exp_neg_le_factorial_div (n : ℕ) {a x : ℝ}
    (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ n * Real.exp (-a * x) ≤ (n.factorial : ℝ) / a ^ n := by
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (a * x) (mul_nonneg ha.le hx) n)
  have he : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
    rw [← Real.exp_add]
    simp only [neg_mul, add_neg_cancel, Real.exp_zero]
  apply (le_div_iff₀ (pow_pos ha n)).mpr
  calc
    (x ^ n * Real.exp (-a * x)) * a ^ n =
        (a * x) ^ n * Real.exp (-a * x) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (a * x) * (n.factorial : ℝ)) * Real.exp (-a * x) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = (n.factorial : ℝ) * (Real.exp (a * x) * Real.exp (-a * x)) := by ring
    _ = (n.factorial : ℝ) := by rw [he, mul_one]

def chartHeatGaussianPolynomialConstant (a : ℝ) (N : ℕ) : ℝ :=
  2 ^ N * (1 + (N.factorial : ℝ) / (a / 2) ^ N)

theorem chartHeatGaussianPolynomialConstant_nonneg {a : ℝ} (ha : 0 < a) (N : ℕ) :
    0 ≤ chartHeatGaussianPolynomialConstant a N := by
  unfold chartHeatGaussianPolynomialConstant
  positivity

theorem chartHeatGaussianPolynomial_absorb {a : ℝ} (ha : 0 < a) (N : ℕ) (r : ℂ) :
    (1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2) ≤
      chartHeatGaussianPolynomialConstant a N * Real.exp (-(a / 2) * ‖r‖ ^ 2) := by
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 ≤ ‖r‖ := norm_nonneg r
  have hp : (1 + ‖r‖) ^ N ≤ 2 ^ N * (1 + (‖r‖ ^ 2) ^ N) := by
    by_cases h : ‖r‖ ≤ 1
    · calc
        _ ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith [pow_nonneg (sq_nonneg ‖r‖) N]) (by positivity)
    · have h1 : 1 ≤ ‖r‖ := le_of_lt (lt_of_not_ge h)
      have hsq : ‖r‖ ≤ ‖r‖ ^ 2 := by nlinarith
      calc
        _ ≤ (2 * ‖r‖) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * ‖r‖ ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (‖r‖ ^ 2) ^ N := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : Real.exp (-b * ‖r‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))
  have hn := real_pow_mul_exp_neg_le_factorial_div N hb (sq_nonneg ‖r‖)
  have hhalf : (1 + ‖r‖) ^ N * Real.exp (-b * ‖r‖ ^ 2) ≤
      chartHeatGaussianPolynomialConstant a N := by
    calc
      _ ≤ (2 ^ N * (1 + (‖r‖ ^ 2) ^ N)) * Real.exp (-b * ‖r‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
      _ = 2 ^ N * (Real.exp (-b * ‖r‖ ^ 2) +
            (‖r‖ ^ 2) ^ N * Real.exp (-b * ‖r‖ ^ 2)) := by ring
      _ ≤ 2 ^ N * (1 + (N.factorial : ℝ) / b ^ N) :=
        mul_le_mul_of_nonneg_left (add_le_add he hn) (by positivity)
      _ = _ := rfl
  have hexp : -a * ‖r‖ ^ 2 = -b * ‖r‖ ^ 2 + -b * ‖r‖ ^ 2 := by dsimp [b]; ring
  rw [hexp, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg _)

theorem integral_chartHeatGaussian_plane {a : ℝ} (ha : 0 < a) :
    (∫ r : ℂ, Real.exp (-a * ‖r‖ ^ 2)) = Real.pi / a := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) ha
  norm_num [Complex.finrank_real_complex] at h
  simpa only [neg_mul] using h

theorem integrable_chartHeatGaussian_plane {a : ℝ} (ha : 0 < a) :
    Integrable (fun r : ℂ => Real.exp (-a * ‖r‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_chartHeatGaussian_plane ha]
  exact div_ne_zero Real.pi_ne_zero ha.ne'

theorem integrable_chartHeatGaussian_one_add_norm_pow {a : ℝ} (ha : 0 < a) (N : ℕ) :
    Integrable (fun r : ℂ => (1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2)) := by
  have hg := (integrable_chartHeatGaussian_plane (half_pos ha)).const_mul
    (chartHeatGaussianPolynomialConstant a N)
  apply hg.mono' (by fun_prop)
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact chartHeatGaussianPolynomial_absorb ha N r)

theorem integral_chartHeatGaussian_one_add_norm_pow_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (∫ r : ℂ, (1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2)) ≤
      chartHeatGaussianPolynomialConstant a N * (2 * Real.pi / a) := by
  calc
    _ ≤ ∫ r : ℂ, chartHeatGaussianPolynomialConstant a N *
        Real.exp (-(a / 2) * ‖r‖ ^ 2) :=
      integral_mono (integrable_chartHeatGaussian_one_add_norm_pow ha N)
        ((integrable_chartHeatGaussian_plane (half_pos ha)).const_mul _)
        (chartHeatGaussianPolynomial_absorb ha N)
    _ = chartHeatGaussianPolynomialConstant a N * (Real.pi / (a / 2)) := by
      rw [integral_const_mul, integral_chartHeatGaussian_plane (half_pos ha)]
    _ = _ := by congr 1; field_simp

end ArithCoh.Archimedean
