module

public import RequestProject.Archimedean.ChartHeatGaussianAngularMoments

/-! Weighted coordinate moments of the literal plane Gaussian. These supply
the diagonal contractions of quadratic metric jets without assumed values. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

private theorem chartHeat_norm_even_step (z : ℂ) (n : ℕ) :
    ‖z‖ ^ 2 * ‖z‖ ^ (2 * n) = ‖z‖ ^ (2 * (n + 1)) := by
  rw [← pow_add]
  congr 1
  omega

theorem integrable_chartHeatGaussian_re_sq_weighted {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun z : ℂ => z.re ^ 2 * ‖z‖ ^ (2 * n) *
      Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_chartHeatGaussian_norm_pow ha (2 * (n + 1))).mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hz : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.im]
  calc
    _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [chartHeat_norm_even_step]

theorem integrable_chartHeatGaussian_im_sq_weighted {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun z : ℂ => z.im ^ 2 * ‖z‖ ^ (2 * n) *
      Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_chartHeatGaussian_norm_pow ha (2 * (n + 1))).mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hz : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.re]
  calc
    _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [chartHeat_norm_even_step]

theorem integrable_chartHeatGaussian_re_mul_im_weighted {a : ℝ}
    (ha : 0 < a) (n : ℕ) :
    Integrable (fun z : ℂ => z.re * z.im * ‖z‖ ^ (2 * n) *
      Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_chartHeatGaussian_norm_pow ha (2 * (n + 1))).mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (2 * n)),
    abs_of_pos (Real.exp_pos _)]
  have hz : |z.re| * |z.im| ≤ ‖z‖ ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
        (abs_nonneg z.im) (norm_nonneg z)
  calc
    _ ≤ ‖z‖ ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hz (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [chartHeat_norm_even_step]

theorem integral_chartHeatGaussian_re_sq_weighted {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ z : ℂ, z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) =
      Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) := by
  have hr := integrable_chartHeatGaussian_re_sq_weighted ha n
  have hi := integrable_chartHeatGaussian_im_sq_weighted ha n
  have hs : (∫ z : ℂ, ‖z‖ ^ (2 * (n + 1)) * Real.exp (-a * ‖z‖ ^ 2)) =
      (∫ z : ℂ, z.re ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) +
        ∫ z : ℂ, z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) := by
    rw [← integral_add hr hi]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [← chartHeat_norm_even_step, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  rw [integral_chartHeatGaussian_norm_even_moment ha (n + 1)] at hs
  have he := integral_chartRadial_re_sq_eq_im_sq
    (fun r => r ^ (2 * n) * Real.exp (-a * r ^ 2))
  simp only [← mul_assoc] at he
  have hhalf : Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) =
      (Real.pi * ((n + 1).factorial : ℝ) / a ^ (n + 1 + 1)) / 2 := by
    ring
  rw [hhalf]
  linarith

theorem integral_chartHeatGaussian_im_sq_weighted {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ z : ℂ, z.im ^ 2 * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) =
      Real.pi * ((n + 1).factorial : ℝ) / (2 * a ^ (n + 2)) := by
  have h := integral_chartRadial_re_sq_eq_im_sq
    (fun r => r ^ (2 * n) * Real.exp (-a * r ^ 2))
  simp only [← mul_assoc] at h
  rw [← h]
  exact integral_chartHeatGaussian_re_sq_weighted ha n

theorem integral_chartHeatGaussian_re_mul_im_weighted (a : ℝ) (n : ℕ) :
    (∫ z : ℂ, z.re * z.im * ‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) = 0 := by
  simpa only [← mul_assoc] using integral_chartRadial_re_mul_im_eq_zero
    (fun r => r ^ (2 * n) * Real.exp (-a * r ^ 2))

end ArithCoh.Archimedean
