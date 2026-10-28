module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedSchur
public import RequestProject.Archimedean.ChartSourceFrozenStrongInitial
public import RequestProject.Archimedean.ChartL2
public import RequestProject.Archimedean.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent

/-! The genuine local corrected action starts at the true psi-squared
multiplier. The literal Volterra correction vanishes in operator norm
at the derived square-root rate. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "b" => LD.Cr
local notation "B₀" => LD.Bh

def chartHeatLocalVolterraCorrectionOperator (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  if ht : 0 < t ∧ t ≤ τ then
    (chartHeatLocalVolterraTailSchur A H hA hH hApos hHpos ψ hψ LD t ht.1 ht.2).operator
  else 0

def chartHeatLocalCorrectedOperator (t : ℝ) : ChartL2 →L[ℂ] ChartL2 :=
  chartSourceFrozenOperatorTotal A hA hApos ψ ψ hψ hψ t -
    chartHeatLocalVolterraCorrectionOperator A H hA hH hApos hHpos ψ hψ LD t

theorem chartHeatLocalCorrectedOperator_eq_schur
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    chartHeatLocalCorrectedOperator A H hA hH hApos hHpos ψ hψ LD t =
      (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ).operator := by
  rw [chartHeatLocalCorrectedOperator,
    chartSourceFrozenOperatorTotal_pos A hA hApos ψ ψ hψ hψ ht,
    chartHeatLocalVolterraCorrectionOperator, dif_pos ⟨ht,htτ⟩,
    chartHeatLocalCorrectedSchur_operator]

end ArithCoh.Archimedean.AtlasPort.UHG.L