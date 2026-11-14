module
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedKernelConvolution
public import RequestProject.Jorgenson.Degeneration.SpinRadialEnvelopeFamilies
public import RequestProject.Jorgenson.Degeneration.SpinRadialShiftedGaussian

/-! Actual uniform envelopes of the shifted Gaussian on the produced unit time
interval, for the existing original-L2 convolution theorem. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialGaussianKernel_le_inv_time {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℝ) :
    radialGaussianKernel t x y ≤ 1 / t := by
  have hs : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
  have hts : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le,Real.sqrt_nonneg t]
  exact (radialGaussianKernel_le_inv_sqrt ht x y).trans
    (by simpa only [one_div] using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) ht hts)

theorem radialShiftedGaussianComplexKernel_norm (M t x y : ℝ) :
    ‖radialShiftedGaussianComplexKernel M t x y‖ = Real.exp (-M * t) * radialGaussianKernel t x y := by
  simp only [radialShiftedGaussianComplexKernel,radialShiftedGaussianKernel,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (radialGaussianKernel_nonneg _ _ _))]

theorem radialShiftedGaussianComplexKernel_measurable (M : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => radialShiftedGaussianComplexKernel M p.1 p.2.1 p.2.2) := by
  have he : Measurable (fun p : ℝ × ℝ × ℝ => Real.exp (-M * p.1)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
  exact Complex.continuous_ofReal.measurable.comp (he.mul radialGaussianKernel_spaceTime_measurable)

theorem radialShiftedGaussianComplexKernel_envelope (M : ℝ) (hM : 0 ≤ M) :
    MeasureHeatKernelEnvelope volume (radialShiftedGaussianComplexKernel M) (fun _ => 1) 1 := by
  have hα {t : ℝ} (ht : 0 < t) : Real.exp (-M * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) ht.le)
  refine ⟨radialShiftedGaussianComplexKernel_measurable M,fun _ _ _ => zero_le_one,?_,?_,?_,?_,?_⟩
  · intro t ht ht1 x
    change Integrable (fun y => ((Real.exp (-M * t) * radialGaussianKernel t x y : ℝ) : ℂ))
    simpa only [Complex.ofReal_mul] using
      (radialGaussianKernel_row_integrable t x).ofReal.const_mul (Real.exp (-M * t) : ℂ)
  · intro t ht ht1 y
    change Integrable (fun x => ((Real.exp (-M * t) * radialGaussianKernel t x y : ℝ) : ℂ))
    simpa only [Complex.ofReal_mul] using
      (radialGaussianKernel_column_integrable t y).ofReal.const_mul (Real.exp (-M * t) : ℂ)
  · intro t ht ht1 x
    simp_rw [radialShiftedGaussianComplexKernel_norm]
    rw [integral_const_mul,radialGaussianKernel_row_mass ht,mul_one]
    exact hα ht
  · intro t ht ht1 y
    simp_rw [radialShiftedGaussianComplexKernel_norm]
    rw [integral_const_mul,radialGaussianKernel_column_mass ht,mul_one]
    exact hα ht
  · intro t ht ht1 x y
    rw [radialShiftedGaussianComplexKernel_norm]
    exact (mul_le_of_le_one_left (radialGaussianKernel_nonneg _ _ _) (hα ht)).trans
      (radialGaussianKernel_le_inv_time ht ht1 x y)

end ArithCoh.Jorgenson.Degeneration.Spin
