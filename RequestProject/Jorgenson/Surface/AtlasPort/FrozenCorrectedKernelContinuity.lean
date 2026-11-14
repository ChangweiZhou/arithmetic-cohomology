module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualSeriesContinuity

/-! Fresh actual corrected-kernel continuity on the finite original chart
array. Both kernel envelopes, the common finite support and the positive
time interval come from the genuine metric and partition construction.
No pointwise kernel equality is inferred from an almost-everywhere one.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance frozenCorrectedContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenCorrectedContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenCorrectedContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "b" => complexFibreFrozenResidualEnvelopeConstant 𝔛 P A H

theorem complexFibreFrozenCountedChartKernel_stripContinuous (T : ℝ) :
    HeatKernelStripContinuous Q T := by
  unfold complexFibreFrozenCountedChartKernel
  exact heatKernelStripContinuous_counted_of_entries
    (complexFibreFrozenChartKernel 𝔛 P A)
    (continuousOn_complexFibreFrozenChartKernel 𝔛 P A) T

theorem complexFibreFrozenCorrectedCountedKernel_stripContinuous :
    HeatKernelStripContinuous (measureHeatCorrectedKernel μ Q E) τ := by
  obtain ⟨B, hB, hQ⟩ := exists_complexFibreFrozenCountedChartKernel_envelope 𝔛 P A H
  have hE := complexFibreFrozenResidualCounted_envelope 𝔛 P A H
  have hτ := complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H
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
    (complexFibreFrozenResidualEnvelopeConstant_pos 𝔛 P A H).le hQ' hE'
    ((complexFibreFrozenResidualResolventTime_small 𝔛 P A H τ le_rfl).trans_lt (by norm_num))
    (complexFibreFrozenCountedChartKernel_stripContinuous 𝔛 P A τ)
    (complexFibreFrozenResidualCountedChartKernel_stripContinuous 𝔛 P A H τ)
    (complexFibreFrozenResidualCountedSupport_measurable 𝔛 P)
    (complexFibreFrozenResidualCountedSupport_finite 𝔛 P)
    (complexFibreFrozenCountedChartKernel_sourceSupport 𝔛 P A τ)
    (complexFibreFrozenResidualCountedChartKernel_sourceSupport 𝔛 P A H τ)

end ArithCoh.Archimedean.AtlasPort