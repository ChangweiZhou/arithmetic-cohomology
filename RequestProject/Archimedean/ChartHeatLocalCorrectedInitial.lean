module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedSchur
public import RequestProject.Archimedean.ChartSourceFrozenStrongInitial
public import RequestProject.Archimedean.ChartL2

/-! The genuine local corrected action starts at the true psi-squared
multiplier. The literal Volterra correction vanishes in operator norm
at the derived square-root rate. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "B₀" => chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ

def chartHeatLocalVolterraCorrectionOperator (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  if ht : 0 < t ∧ t ≤ τ then
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ t ht.1 ht.2).operator
  else 0

def chartHeatLocalCorrectedOperator (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  chartSourceFrozenOperatorTotal A hA hApos ψ ψ hψ hψ t -
    chartHeatLocalVolterraCorrectionOperator A H hA hH hApos hHpos ψ hψ t

theorem chartHeatLocalCorrectedOperator_eq_schur
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    chartHeatLocalCorrectedOperator A H hA hH hApos hHpos ψ hψ t =
      (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).operator := by
  rw [chartHeatLocalCorrectedOperator,
    chartSourceFrozenOperatorTotal_pos A hA hApos ψ ψ hψ hψ ht,
    chartHeatLocalVolterraCorrectionOperator, dif_pos ⟨ht,htτ⟩,
    chartHeatLocalCorrectedSchur_operator]

theorem chartHeatLocalVolterraCorrectionOperator_norm_le_all (t : ℝ) :
    ‖chartHeatLocalVolterraCorrectionOperator A H hA hH hApos hHpos ψ hψ t‖ ≤
      4*B₀*b*Real.sqrt t := by
  by_cases ht : 0 < t ∧ t ≤ τ
  · rw [chartHeatLocalVolterraCorrectionOperator, dif_pos ht]
    exact chartHeatLocalVolterraTailSchur_norm_le A H hA hH hApos hHpos ψ hψ t ht.1 ht.2
  · rw [chartHeatLocalVolterraCorrectionOperator, dif_neg ht, norm_zero]
    have hB := chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ
    have hb := chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ
    positivity

theorem tendsto_chartHeatLocalVolterraCorrectionOperator_zero :
    Tendsto (chartHeatLocalVolterraCorrectionOperator A H hA hH hApos hHpos ψ hψ)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => 4*B₀*b*Real.sqrt t) :=
    continuous_const.mul Real.continuous_sqrt
  apply squeeze_zero_norm' (Eventually.of_forall
    (chartHeatLocalVolterraCorrectionOperator_norm_le_all A H hA hH hApos hHpos ψ hψ))
  simpa only [Real.sqrt_zero,mul_zero] using hc.tendsto 0

theorem tendsto_chartHeatLocalCorrectedOperator (u : ChartL2) :
    Tendsto (fun t => chartHeatLocalCorrectedOperator A H hA hH hApos hHpos ψ hψ t u)
      (𝓝[>] 0) (𝓝 (chartCutoffL2Multiplier ψ ψ hψ hψ u)) := by
  have hev : Continuous (fun T : ChartL2 →L[ℂ] ChartL2 => T u) :=
    continuous_id.clm_apply continuous_const
  have hz : Tendsto (fun t => chartHeatLocalVolterraCorrectionOperator A H hA hH hApos hHpos ψ hψ t u)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [ContinuousLinearMap.zero_apply] using
      (hev.tendsto (0 : ChartL2 →L[ℂ] ChartL2)).comp
        (tendsto_chartHeatLocalVolterraCorrectionOperator_zero A H hA hH hApos hHpos ψ hψ)
  simpa only [chartHeatLocalCorrectedOperator,ContinuousLinearMap.sub_apply,sub_zero] using
    (tendsto_chartSourceFrozenOperatorTotal A hA hApos ψ ψ hψ hψ u).sub
      (hz.mono_left nhdsWithin_le_nhds)

end ArithCoh.Archimedean

