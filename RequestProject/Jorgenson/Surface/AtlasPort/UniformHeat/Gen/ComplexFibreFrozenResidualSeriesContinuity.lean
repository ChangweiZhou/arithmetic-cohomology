module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualSupport
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Archimedean.HeatKernelResidualContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base

/-! Fresh adaptation requiring current-closure Lean validation.
The literal original residual series has the common compact supports
and joint positive-time strip continuity required by its L2 realization. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance frozenSeriesContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenSeriesContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenSeriesContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "Φ" => complexFibreFrozenResidualSeries 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenResidualSeries_stripContinuous : HeatKernelStripContinuous Φ τ := by
  have he := ED.envE
  have ht := complexFibreFrozenResidualResolventTime_le_one 𝔛 P A H ED
  have he' : MeasureHeatKernelEnvelope μ E
      (heatResidualProfile (ED.b) 0) τ :=
    ⟨he.measurable, fun u hu huτ => he.nonneg u hu (huτ.trans ht),
      fun u hu huτ => he.row_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.column_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.row_mass u hu (huτ.trans ht),
      fun u hu huτ => he.column_mass u hu (huτ.trans ht),
      fun u hu huτ => he.sup_bound u hu (huτ.trans ht)⟩
  exact heatKernelStripContinuous_residualSum μ
    (ED.b_pos).le he'
    ((complexFibreFrozenResidualResolventTime_small 𝔛 P A H ED τ le_rfl).trans_lt (by norm_num))
    (complexFibreFrozenResidualCountedChartKernel_stripContinuous 𝔛 P A H τ)
    (complexFibreFrozenResidualCountedSupport_measurable 𝔛 P)
    (complexFibreFrozenResidualCountedSupport_finite 𝔛 P)
    (complexFibreFrozenResidualCountedChartKernel_sourceSupport 𝔛 P A H τ)

end ArithCoh.Archimedean.AtlasPort.UHG