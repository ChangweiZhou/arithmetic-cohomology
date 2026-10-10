module

public import RequestProject.Archimedean.ChartHeatLocalResidualComparisonBounds
public import RequestProject.Archimedean.HeatKernelParametrixRemainder

/-! The actual localized cutoff residual has a convergent Volterra correction.
Its genuine infinite tail after the first two corrections is uniformly
O(sqrt(t)). No pointwise tail estimate is supplied as an assumption. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem exists_chartHeatLocalFullVolterraTailBound {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ M ≥ 0, ∀ t > 0, t ≤ τ → ∀ x y : ℂ,
      Summable (fun n => measureHeatParametrixTerm volume
        (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) n t x y) ∧
      ‖measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel A ψ)
          (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x y -
        (chartHeatLocalizedFirstKernel A ψ t x y -
          measureHeatConvolution volume (chartHeatLocalizedFirstKernel A ψ)
            (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x y +
          measureHeatConvolution volume (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution volume
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
              (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)) t x y)‖ ≤
        M * Real.sqrt t := by
  obtain ⟨B,hB,C,hC,hQ,hU,hF,hD⟩ :=
    exists_chartHeatLocalResidualComparisonEnvelopes A H hA hH hApos hHpos ψ hψ
  have hE : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1 := by
    have hp : heatResidualProfile C 0 = fun t => C / Real.sqrt t := by
      funext t
      simp only [heatResidualProfile, pow_zero, mul_one]
    rw [hp]
    exact hF
  let d : ℝ := 4 * Real.pi * (C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let τ : ℝ := min 1 ((d⁻¹)^2)
  have hτ : 0 < τ := by
    change 0 < min (1 : ℝ) ((d⁻¹)^2)
    exact lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr hd))
  refine ⟨τ,hτ,min_le_left _ _,32*Real.pi^2*B*C^3,by positivity,?_⟩
  intro t ht htτ x y
  have ht1 : t ≤ 1 := htτ.trans (min_le_left _ _)
  have htsq : t ≤ (d⁻¹)^2 := htτ.trans (min_le_right _ _)
  have hsqrt : Real.sqrt t ≤ d⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr hd).le,htsq⟩
  have hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2 := by
    calc
      _ ≤ (2*Real.pi*C)*d⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2*Real.pi*C)/d := by rw [div_eq_mul_inv]
      _ ≤ 1/2 := by
        apply (div_le_iff₀ hd).2
        dsimp [d]
        nlinarith [Real.pi_pos]
  have hsmall : 2*Real.pi*C*Real.sqrt t < 1 :=
    hhalf.trans_lt (by norm_num)
  refine ⟨summable_measureHeatParametrixTerm volume hB hC hQ hE ht ht1 hsmall x y,?_⟩
  rw [measureHeatCorrectedKernel_eq_three_sub_tail volume hB hC hQ hE ht ht1 hsmall]
  have hnorm : ∀ a b : ℂ, ‖a-b-a‖ = ‖b‖ := by
    intro a b
    have he : a-b-a = -b := by ring
    rw [he,norm_neg]
  rw [hnorm]
  exact norm_measureHeatParametrixTail_two_le volume hB hC hQ hE ht ht1 hhalf x y

end ArithCoh.Archimedean
