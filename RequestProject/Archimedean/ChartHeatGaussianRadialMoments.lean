module

public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import Mathlib.MeasureTheory.Integral.Gamma

/-! Exact radial Gaussian moments used to evaluate the local heat
coefficients. The common formula follows from Mathlib's polar-coordinate
Gamma integral, with no moment values supplied as hypotheses. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem integrable_chartHeatGaussian_norm_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ n * Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_chartHeatGaussian_one_add_norm_pow ha n).mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg z) (by linarith : ‖z‖ ≤ 1 + ‖z‖) n)
    (Real.exp_nonneg _)

theorem integral_chartHeatGaussian_norm_even_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) =
      Real.pi * (n.factorial : ℝ) / a ^ (n + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow
    (p := 2) (q := (2 * n : ℕ)) (b := a) (by norm_num)
    (lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _)) ha
  have hp : ((2 * n : ℕ) + 2 : ℝ) / 2 = (n : ℝ) + 1 := by push_cast; ring
  have hn : -((2 * n : ℕ) + 2 : ℝ) / 2 = -((n : ℝ) + 1) := by push_cast; ring
  rw [hp, hn, Real.Gamma_nat_eq_factorial, Real.rpow_neg ha.le] at h
  have hc : (n : ℝ) + 1 = (n + 1 : ℕ) := by push_cast; rfl
  rw [hc, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  convert h using 1 <;> ring

theorem integral_chartHeatGaussian_norm_sq {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a ^ 2 := by
  simpa using integral_chartHeatGaussian_norm_even_moment ha 1

theorem integral_chartHeatGaussian_norm_fourth {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, ‖z‖ ^ 4 * Real.exp (-a * ‖z‖ ^ 2)) = 2 * Real.pi / a ^ 3 := by
  simpa [Nat.factorial, mul_comm] using integral_chartHeatGaussian_norm_even_moment ha 2

theorem integral_chartHeatGaussian_norm_sixth {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, ‖z‖ ^ 6 * Real.exp (-a * ‖z‖ ^ 2)) = 6 * Real.pi / a ^ 4 := by
  have h := integral_chartHeatGaussian_norm_even_moment ha 3
  norm_num [Nat.factorial] at h
  simpa only [neg_mul, mul_comm Real.pi (6 : ℝ)] using h

end ArithCoh.Archimedean
