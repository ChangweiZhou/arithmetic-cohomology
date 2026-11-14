module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualSupport
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Archimedean.HeatKernelResidualContinuity
public import RequestProject.Archimedean.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.Base

/-! Fresh adaptation requiring current-closure Lean validation.
The literal original residual series has the common compact supports
and joint positive-time strip continuity required by its L2 realization. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenSeriesContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenSeriesContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenSeriesContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenSeriesContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualSeries C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

theorem complexFibreFrozenResidualSeries_stripContinuous : HeatKernelStripContinuous Φ τ := by
  have he := ED.envE
  have ht := complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H ED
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
    ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H ED τ le_rfl).trans_lt (by norm_num))
    (complexFibreFrozenResidualCountedChartKernel_stripContinuous C σ hSmooth L P A H τ)
    (complexFibreFrozenResidualCountedSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenResidualCountedSupport_finite C σ hSmooth L P)
    (complexFibreFrozenResidualCountedChartKernel_sourceSupport C σ hSmooth L P A H τ)

end ArithCoh.Archimedean.UHG