module

public import RequestProject.Archimedean.ComplexFibreFrozenVolterraRemainder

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

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance genBasePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance genBaseIndexMeasurable : MeasurableSpace P.frames := ⊤

/-- Valid (not chosen) envelope constants for the frozen parametrix `Q` and its residual `E`. -/
structure FrozenEnvelopeData where
  B : ℝ
  B_pos : 0 < B
  envQ : MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
    (complexFibreFrozenCountedChartKernel C σ hSmooth L P A) (fun _ => B) 1
  b : ℝ
  b_pos : 0 < b
  envE : MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
    (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H)
    (heatResidualProfile b 0) 1

/-- The repo's chosen constants form valid envelope data. -/
def FrozenEnvelopeData.chosen : FrozenEnvelopeData C σ hSmooth L P A H where
  B := complexFibreFrozenChartEnvelopeConstant C σ hSmooth L P A H
  B_pos := complexFibreFrozenChartEnvelopeConstant_pos C σ hSmooth L P A H
  envQ := complexFibreFrozenCounted_envelope C σ hSmooth L P A H
  b := complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H
  b_pos := complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H
  envE := complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H

end ArithCoh.Archimedean.UHG
