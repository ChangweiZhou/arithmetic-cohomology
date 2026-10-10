module

public import RequestProject.Archimedean.ChartHeatGaussianRadialMoments
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.LinearCombination

/-! Odd and translated first Gaussian moments for actual real-linear maps
on the plane. Integrability is derived from the radial Gaussian bound. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem integrable_chartHeatGaussian_linear_weighted {a : ℝ} (ha : 0 < a)
    (n : ℕ) (L : ℂ →L[ℝ] ℂ) :
    Integrable (fun z : ℂ => L z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) := by
  apply ((integrable_chartHeatGaussian_norm_pow ha (2 * n + 1)).const_mul ‖L‖).mono'
    (by fun_prop)
  filter_upwards [] with z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (‖L‖ * ‖z‖) * (‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (L.le_opNorm z) (by positivity)
    _ = ‖L‖ * (‖z‖ ^ (2 * n + 1) * Real.exp (-a * ‖z‖ ^ 2)) := by
      rw [pow_succ]
      ring

theorem integral_chartHeatGaussian_linear_weighted (a : ℝ)
    (n : ℕ) (L : ℂ →L[ℝ] ℂ) :
    (∫ z : ℂ, L z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) = 0 := by
  have h := integral_neg_eq_self
    (fun z : ℂ => L z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) volume
  simp only [map_neg, norm_neg, neg_mul, integral_neg] at h
  have hz : (2 : ℂ) * (∫ z : ℂ, L z *
      ((‖z‖ ^ (2 * n) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) : ℂ)) = 0 := by
    simp only [neg_mul] at h ⊢
    linear_combination -h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem integrable_chartHeatGaussian_linear {a : ℝ} (ha : 0 < a)
    (L : ℂ →L[ℝ] ℂ) :
    Integrable (fun z : ℂ => L z * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) := by
  simpa using integrable_chartHeatGaussian_linear_weighted ha 0 L

theorem integral_chartHeatGaussian_linear (a : ℝ) (L : ℂ →L[ℝ] ℂ) :
    (∫ z : ℂ, L z * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) = 0 := by
  simpa using integral_chartHeatGaussian_linear_weighted a 0 L

theorem integral_chartHeatGaussian_mass {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a := by
  simpa using integral_chartHeatGaussian_norm_even_moment ha 0

theorem integrable_chartHeatGaussian_translated_linear {a : ℝ} (ha : 0 < a)
    (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    Integrable (fun z : ℂ => L (z + m) * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) := by
  have hgauss : Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) := by
    simpa using integrable_chartHeatGaussian_norm_pow ha 0
  apply ((integrable_chartHeatGaussian_linear ha L).add
    (hgauss.ofReal.const_mul (L m))).congr
  filter_upwards [] with z
  change L z * (Real.exp (-a * ‖z‖ ^ 2) : ℂ) +
    L m * (Real.exp (-a * ‖z‖ ^ 2) : ℂ) =
      L (z + m) * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)
  rw [map_add, add_mul]

theorem integral_chartHeatGaussian_translated_linear {a : ℝ} (ha : 0 < a)
    (L : ℂ →L[ℝ] ℂ) (m : ℂ) :
    (∫ z : ℂ, L (z + m) * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) =
      (Real.pi / a : ℂ) * L m := by
  have hlin := integrable_chartHeatGaussian_linear ha L
  have hgauss : Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) := by
    simpa using integrable_chartHeatGaussian_norm_pow ha 0
  have hc : Integrable (fun z : ℂ => L m * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) :=
    hgauss.ofReal.const_mul (L m)
  calc
    _ = ∫ z : ℂ, L z * (Real.exp (-a * ‖z‖ ^ 2) : ℂ) +
        L m * (Real.exp (-a * ‖z‖ ^ 2) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [map_add, add_mul]
    _ = (∫ z : ℂ, L z * (Real.exp (-a * ‖z‖ ^ 2) : ℂ)) +
        ∫ z : ℂ, L m * (Real.exp (-a * ‖z‖ ^ 2) : ℂ) :=
      integral_add hlin hc
    _ = _ := by
      rw [integral_chartHeatGaussian_linear, integral_const_mul,
        integral_complex_ofReal, integral_chartHeatGaussian_mass ha]
      simp only [zero_add, Complex.ofReal_div]
      ring

end ArithCoh.Archimedean
