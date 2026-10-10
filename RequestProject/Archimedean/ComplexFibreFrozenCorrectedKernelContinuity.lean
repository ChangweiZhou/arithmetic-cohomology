module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualSeriesContinuity

/-! Fresh actual corrected-kernel continuity on the finite original chart
array. Both kernel envelopes, the common finite support and the positive
time interval come from the genuine metric and partition construction.
No pointwise kernel equality is inferred from an almost-everywhere one.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenCorrectedContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenCorrectedContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenCorrectedContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenCorrectedContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H

theorem complexFibreFrozenCountedChartKernel_stripContinuous (T : ℝ) :
    HeatKernelStripContinuous Q T := by
  unfold complexFibreFrozenCountedChartKernel
  exact heatKernelStripContinuous_counted_of_entries
    (complexFibreFrozenChartKernel C σ hSmooth L P A)
    (continuousOn_complexFibreFrozenChartKernel C σ hSmooth L P A) T

theorem complexFibreFrozenCorrectedCountedKernel_stripContinuous :
    HeatKernelStripContinuous (measureHeatCorrectedKernel μ Q E) τ := by
  obtain ⟨B, hB, hQ⟩ := exists_complexFibreFrozenCountedChartKernel_envelope C σ hSmooth L P A H
  have hE := complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H
  have hτ := complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H
  have hQ' : MeasureHeatKernelEnvelope μ Q (fun _ => B) τ :=
    ⟨hQ.measurable, fun t ht htτ => hQ.nonneg t ht (htτ.trans hτ),
      fun t ht htτ => hQ.row_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hQ.column_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hQ.row_mass t ht (htτ.trans hτ),
      fun t ht htτ => hQ.column_mass t ht (htτ.trans hτ),
      fun t ht htτ => hQ.sup_bound t ht (htτ.trans hτ)⟩
  have hE' : MeasureHeatKernelEnvelope μ E (heatResidualProfile b 0) τ :=
    ⟨hE.measurable, fun t ht htτ => hE.nonneg t ht (htτ.trans hτ),
      fun t ht htτ => hE.row_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hE.column_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hE.row_mass t ht (htτ.trans hτ),
      fun t ht htτ => hE.column_mass t ht (htτ.trans hτ),
      fun t ht htτ => hE.sup_bound t ht (htτ.trans hτ)⟩
  exact heatKernelStripContinuous_correctedKernel μ hB.le
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le hQ' hE'
    ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H τ le_rfl).trans_lt (by norm_num))
    (complexFibreFrozenCountedChartKernel_stripContinuous C σ hSmooth L P A τ)
    (complexFibreFrozenResidualCountedChartKernel_stripContinuous C σ hSmooth L P A H τ)
    (complexFibreFrozenResidualCountedSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenResidualCountedSupport_finite C σ hSmooth L P)
    (complexFibreFrozenCountedChartKernel_sourceSupport C σ hSmooth L P A τ)
    (complexFibreFrozenResidualCountedChartKernel_sourceSupport C σ hSmooth L P A H τ)

end ArithCoh.Archimedean
