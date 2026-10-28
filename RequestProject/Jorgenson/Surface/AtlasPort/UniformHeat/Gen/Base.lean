module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenVolterraRemainder

/-!
# Envelope data for the global frozen Volterra construction

The repo's global corrected heat kernel `Hcorr = measureHeatCorrectedKernel μ Q E` does not
depend on any constant, but every statement about it is made on the time window
`t ≤ min 1 (4πb)⁻²` where `b` (and the chart constant `B`) are *chosen* by `Classical.choose`
(`complexFibreFrozenResidualEnvelopeConstant`, `complexFibreFrozenChartEnvelopeConstant`).
A chosen constant cannot be bounded along a family of metrics. The files in
`UniformHeat/Gen/` re-derive the needed part of the theory for an *arbitrary* pair of valid
envelope constants, bundled in `FrozenEnvelopeData`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance genBaseIndexMeasurable : MeasurableSpace P.frames := ⊤

/-- Valid (not chosen) envelope constants for the frozen parametrix `Q` and its residual `E`. -/
structure FrozenEnvelopeData where
  B : ℝ
  B_pos : 0 < B
  envQ : MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
    (complexFibreFrozenCountedChartKernel 𝔛 P A) (fun _ => B) 1
  b : ℝ
  b_pos : 0 < b
  envE : MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
    (complexFibreFrozenResidualCountedChartKernel 𝔛 P A H)
    (heatResidualProfile b 0) 1

/-- The repo's chosen constants form valid envelope data. -/
def FrozenEnvelopeData.chosen : FrozenEnvelopeData 𝔛 P A H where
  B := complexFibreFrozenChartEnvelopeConstant 𝔛 P A H
  B_pos := complexFibreFrozenChartEnvelopeConstant_pos 𝔛 P A H
  envQ := complexFibreFrozenCounted_envelope 𝔛 P A H
  b := complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H
  b_pos := complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H
  envE := complexFibreFrozenResidualCounted_envelope 𝔛 P A H

end ArithCoh.Archimedean.AtlasPort.UHG