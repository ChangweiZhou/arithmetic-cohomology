module

public import RequestProject.Archimedean.ChartHeatGaussianRadialMoments
public import Mathlib.Analysis.Complex.Isometry

/-! Angular cancellation and coordinate moments for the actual plane
Gaussian, obtained from volume-preserving quarter-turn and conjugation. -/

@[expose] public noncomputable section

open MeasureTheory Metric

namespace ArithCoh.Archimedean

theorem integral_chartRadial_re_sq_eq_im_sq (F : ℝ → ℝ) :
    (∫ z : ℂ, z.re ^ 2 * F ‖z‖) = ∫ z : ℂ, z.im ^ 2 * F ‖z‖ := by
  let u : Circle := ⟨Complex.I, by
    apply mem_sphere_zero_iff_norm.mpr
    exact Complex.norm_I⟩
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := rotation u
  have he (z : ℂ) : (e z).re = -z.im := by
    simp [e, u, rotation_apply, Complex.mul_re]
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : ℂ => z.re ^ 2 * F ‖z‖)
  simp only [he, e.norm_map, neg_sq] at h
  exact h.symm

theorem integral_chartRadial_re_mul_im_eq_zero (F : ℝ → ℝ) :
    (∫ z : ℂ, z.re * z.im * F ‖z‖) = 0 := by
  have h := Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding
    (fun z : ℂ => z.re * z.im * F ‖z‖)
  change (∫ z : ℂ, (star z).re * (star z).im * F ‖star z‖) = _ at h
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, norm_star, Complex.norm_conj,
    mul_neg, neg_mul, integral_neg] at h
  linarith

theorem integral_chartHeatGaussian_re_sq {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, z.re ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / (2 * a ^ 2) := by
  have hre (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.im]
  have him (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.re]
  have hr : Integrable (fun z : ℂ => z.re ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) := by
    apply (integrable_chartHeatGaussian_norm_pow ha 2).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hre z) (Real.exp_nonneg _)
  have hi : Integrable (fun z : ℂ => z.im ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) := by
    apply (integrable_chartHeatGaussian_norm_pow ha 2).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (him z) (Real.exp_nonneg _)
  have hs : (∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) =
      (∫ z : ℂ, z.re ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) +
        ∫ z : ℂ, z.im ^ 2 * Real.exp (-a * ‖z‖ ^ 2) := by
    rw [← integral_add hr hi]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [integral_chartHeatGaussian_norm_sq ha] at hs
  have he := integral_chartRadial_re_sq_eq_im_sq (fun r => Real.exp (-a * r ^ 2))
  have hhalf : Real.pi / (2 * a ^ 2) = (Real.pi / a ^ 2) / 2 := by ring
  rw [hhalf]
  linarith

theorem integral_chartHeatGaussian_im_sq {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, z.im ^ 2 * Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / (2 * a ^ 2) := by
  rw [← integral_chartRadial_re_sq_eq_im_sq (fun r => Real.exp (-a * r ^ 2))]
  exact integral_chartHeatGaussian_re_sq ha

end ArithCoh.Archimedean
