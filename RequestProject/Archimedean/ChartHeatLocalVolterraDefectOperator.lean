module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Archimedean.ChartHeatLocalVolterraMultiplierDefect
public import RequestProject.Archimedean.ChartL2CutoffMultiplier

/-! The genuine local inhomogeneous forcing operator has the literal
multiplier-defect kernel. Its time measurability and half-power norm bound
come from the actual residual series and the genuine cutoff multiplier. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "Φ" => chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ

def chartHeatLocalVolterraDefectOperator (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.id ℂ ChartL2 - M).comp (Φ t)

theorem chartHeatLocalVolterraDefectOperator_apply (t : ℝ) (u : ChartL2) :
    chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ t u =
      Φ t u - M (Φ t u) := rfl

theorem chartHeatLocalVolterraDefectOperator_ae_eq_integral
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    (chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ t u : ℂ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℂ, chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ t x y * u y := by
  rw [chartHeatLocalVolterraDefectOperator_apply]
  filter_upwards [Lp.coeFn_sub (Φ t u) (M (Φ t u)),
    chartHeatLocalResidualResolvent_ae_eq_integral A H hA hH hApos hHpos ψ hψ ht htτ u,
    chartCutoffL2Multiplier_ae_eq ψ ψ hψ hψ (Φ t u)] with x hsub hΦ hM
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hM, hΦ]
  simp only [chartHeatLocalVolterraMultiplierDefect, mul_assoc, integral_const_mul]
  ring

theorem chartHeatLocalVolterraDefectOperator_apply_norm_le
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    ‖chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ t u‖ ≤
      (4*b*‖u‖)*(Real.sqrt t)⁻¹ := by
  rw [chartHeatLocalVolterraDefectOperator_apply]
  have hM : ‖M (Φ t u)‖ ≤ ‖Φ t u‖ :=
    ((M).le_opNorm (Φ t u)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (chartCutoffL2Multiplier_norm_le ψ ψ hψ hψ) (norm_nonneg (Φ t u)))
  have hΦ := chartHeatLocalResidualResolvent_apply_norm_le A H hA hH hApos hHpos ψ hψ u ht htτ
  calc
    _ ≤ ‖Φ t u‖ + ‖M (Φ t u)‖ := norm_sub_le _ _
    _ ≤ (2*b*‖u‖)*(Real.sqrt t)⁻¹ + (2*b*‖u‖)*(Real.sqrt t)⁻¹ :=
      add_le_add hΦ (hM.trans hΦ)
    _ = _ := by ring

theorem chartHeatLocalVolterraDefectOperator_aestronglyMeasurable (u : ChartL2)
    (T : ℝ) (hT : T ≤ τ) :
    AEStronglyMeasurable (fun t => chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ t u)
      (volume.restrict (Ioo 0 T)) := by
  exact (ContinuousLinearMap.id ℂ ChartL2 - M).continuous.comp_aestronglyMeasurable
    (chartHeatLocalResidualResolvent_aestronglyMeasurable A H hA hH hApos hHpos ψ hψ u T hT)

theorem chartHeatLocalVolterraDefectOperator_integrableOn (u : ChartL2)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ τ) :
    IntegrableOn (fun t => chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ t u)
      (Ioo 0 T) :=
  (ContinuousLinearMap.id ℂ ChartL2 - M).integrable_comp
    (chartHeatLocalResidualResolvent_integrableOn A H hA hH hApos hHpos ψ hψ u hTpos hT)

end ArithCoh.Archimedean

