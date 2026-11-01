module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedSchur

/-!
# Envelope data for the local (chart) Volterra construction

As for the global construction (`UniformHeat/Gen/Base.lean`), the local corrected kernel is a
literal series, but its time window is cut by *chosen* constants
(`chartHeatLocalResidualEnvelopeConstant`, `chartHeatLocalHeatEnvelopeConstant`). The files
in `UniformHeat/Gen2/` re-derive the needed local and comparison theory for arbitrary valid
local envelope constants `LocalEnvelopeData`.
-/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

/-- Valid (not chosen) local envelope constants. -/
structure LocalEnvelopeData where
  cutoff_le : ∀ z, ‖ψ z‖ ≤ 1 := hψ
  Cr : ℝ
  Cr_nonneg : 0 ≤ Cr
  envR : MeasureHeatKernelEnvelope (volume : Measure ℂ)
    (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) (heatResidualProfile Cr 0) 1
  Bh : ℝ
  Bh_nonneg : 0 ≤ Bh
  envH : MeasureHeatKernelEnvelope (volume : Measure ℂ)
    (chartHeatLocalizedFirstKernel A ψ) (fun _ => Bh) 1

include hψ in
theorem LocalEnvelopeData.nonempty :
    Nonempty (LocalEnvelopeData A H hA hH hApos hHpos ψ hψ) :=
  ⟨⟨hψ, _, chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ,
    chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ,
    _, chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ,
    chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ⟩⟩

end ArithCoh.Archimedean.AtlasPort.UHG.L