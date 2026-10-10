module

public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Reconstructed exact beta integral for the half-power time convolution. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

private theorem complex_cpow_negative_half {a : ℝ} (ha : 0 ≤ a) :
    (a : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt a)⁻¹ : ℝ) := by
  have he : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
  rw [he, ← Complex.ofReal_cpow ha, Real.rpow_neg ha, ← Real.sqrt_eq_rpow]

private theorem complex_beta_half_half :
    Complex.betaIntegral (1 / 2) (1 / 2) = (Real.pi : ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  have he : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
  rw [he, Complex.Gamma_one, div_one]
  have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2)
  have hs : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  rw [hs, mul_one_div, Complex.sin_pi_div_two, div_one] at h
  exact h

theorem integral_chartHeatTime_inv_sqrt_pair {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioo 0 t, (Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹) = Real.pi := by
  have hscaled := Complex.betaIntegral_scaled (1 / 2) (1 / 2) ht
  have he : (1 / 2 : ℂ) + 1 / 2 - 1 = 0 := by ring
  have hm : (1 / 2 : ℂ) - 1 = -(1 / 2) := by ring
  rw [he, Complex.cpow_zero, one_mul, complex_beta_half_half] at hscaled
  simp only [hm] at hscaled
  have heq : (∫ s in (0 : ℝ)..t,
      (((Real.sqrt (t - s))⁻¹ * (Real.sqrt s)⁻¹ : ℝ) : ℂ)) = (Real.pi : ℂ) := by
    rw [← hscaled]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    dsimp only
    rw [← Complex.ofReal_sub, complex_cpow_negative_half hs.1,
      complex_cpow_negative_half (sub_nonneg.mpr hs.2)]
    push_cast
    ring
  rw [intervalIntegral.integral_ofReal] at heq
  have hr := Complex.ofReal_injective heq
  simpa only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] using hr

end ArithCoh.Archimedean
