module

public import RequestProject.Archimedean.ChartHeatLocalizedUnitGaussianBounds
public import RequestProject.Archimedean.ChartHeatLocalizedFullResidual

/-! A common Gaussian rate for the actual Q, full residual, unit residual,
and their literal cutoff commutator. All constants come from compact metric
data. The resulting genuine envelopes supply joint absolute integrability. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatGaussian_exp_rate_mono {a c t : ℝ} (hca : c ≤ a) (ht : 0 < t)
    (z : ℂ) :
    Real.exp (-a*‖z‖^2/t) ≤ Real.exp (-c*‖z‖^2/t) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hca) (sq_nonneg _)) ht.le)

theorem exists_chartHeatLocalResidualComparisonBounds {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ c > 0, ∃ B > 0, ∃ C > 0, ∀ t > 0, t ≤ 1 → ∀ x y : ℂ,
      ‖chartHeatLocalizedFirstKernel A ψ t x y‖ ≤
        B/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) ∧
      ‖chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ t x y‖ ≤
        (C/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) := by
  obtain ⟨a,ha,B,hB,cU,hcU,CU,hCU,hunit⟩ :=
    exists_chartHeatLocalizedUnitGaussianBounds A H hA hH hApos hHpos ψ hψ
  obtain ⟨cF,hcF,CF,hCF,hfull⟩ :=
    exists_chartHeatLocalizedFullResidualGaussianBound A H hA hH hApos hHpos ψ hψ
  let c := min a (min cU cF)
  have hc : 0 < c := lt_min ha (lt_min hcU hcF)
  have hca : c ≤ a := min_le_left _ _
  have hcU' : c ≤ cU := (min_le_right _ _).trans (min_le_left _ _)
  have hcF' : c ≤ cF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,B,hB,CU+CF,add_pos hCU hCF,?_⟩
  intro t ht ht1 x y
  let J := (1/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ ≤ CU*J := by
    calc
      _ ≤ (CU/Real.sqrt t)/t*Real.exp (-cU*‖x-y‖^2/t) := (hunit t ht ht1 x y).2
      _ ≤ (CU/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) :=
        mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hcU' ht (x-y)) (by positivity)
      _ = _ := by dsimp [J]; ring
  have hF : ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ ≤ CF*J := by
    calc
      _ ≤ (CF/Real.sqrt t)/t*Real.exp (-cF*‖x-y‖^2/t) := hfull t ht ht1 x y
      _ ≤ (CF/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) :=
        mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hcF' ht (x-y)) (by positivity)
      _ = _ := by dsimp [J]; ring
  have hscale : (CU+CF)*J = ((CU+CF)/Real.sqrt t)/t*Real.exp (-c*‖x-y‖^2/t) := by
    dsimp [J]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · exact (hunit t ht ht1 x y).1.trans
      (mul_le_mul_of_nonneg_left (chartHeatGaussian_exp_rate_mono hca ht (x-y)) (by positivity))
  · rw [← hscale]
    exact hU.trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
  · rw [← hscale]
    exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) hJ)
  · rw [← hscale]
    calc
      _ ≤ ‖chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ t x y‖ +
          ‖chartHeatLocalizedUnitResidual A H ψ t x y‖ := norm_sub_le _ _
      _ ≤ CF*J+CU*J := add_le_add hF hU
      _ = _ := by ring

theorem exists_chartHeatLocalResidualComparisonEnvelopes {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ B ≥ 0, ∃ C ≥ 0,
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (fun _ => B) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatLocalizedUnitResidual A H ψ)
        (fun t => C/Real.sqrt t) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) (fun t => C/Real.sqrt t) 1 ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ) (fun t => C/Real.sqrt t) 1 := by
  obtain ⟨c,hc,B,hB,C,hC,hbound⟩ :=
    exists_chartHeatLocalResidualComparisonBounds A H hA hH hApos hHpos ψ hψ
  have hQ := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedFirstKernel A hA.continuousOn ψ)
    (fun _ _ _ => hB.le) (fun t ht ht1 x y => (hbound t ht ht1 x y).1)
  have hU := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedUnitResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.1)
  have hF := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.2.1)
  have hD := chartHeatGaussianPlaneKernelEnvelope (T := 1) hc
    (measurable_chartHeatLocalizedCutoffCommutator A H hA hH hApos hHpos ψ)
    (fun t _ _ => div_nonneg hC.le (Real.sqrt_nonneg t))
    (fun t ht ht1 x y => (hbound t ht ht1 x y).2.2.2)
  refine ⟨(1+Real.pi/c)*B,by positivity,(1+Real.pi/c)*C,by positivity,hQ,?_,?_,?_⟩
  · simpa only [div_eq_mul_inv,mul_assoc] using hU
  · simpa only [div_eq_mul_inv,mul_assoc] using hF
  · simpa only [div_eq_mul_inv,mul_assoc] using hD

end ArithCoh.Archimedean
