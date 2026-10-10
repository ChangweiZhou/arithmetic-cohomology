module

public import RequestProject.Archimedean.ComplexFibreFrozenResidualSupport
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolvent
public import RequestProject.Archimedean.HeatKernelResidualContinuity

/-! Fresh adaptation requiring current-closure Lean validation.
The literal original residual series has the common compact supports
and joint positive-time strip continuity required by its L2 realization. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenSeriesContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance frozenSeriesContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance frozenSeriesContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance frozenSeriesContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "Φ" => complexFibreFrozenResidualSeries C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H

theorem heatKernelStripContinuous_counted_of_entries
    {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (F : I → I → ℝ → ℂ → ℂ → ℂ)
    (hF : ∀ i j, ContinuousOn
      (fun p : ℝ × ℂ × ℂ => F i j p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (T : ℝ) :
    HeatKernelStripContinuous (fun (t : ℝ) (x y : I × ℂ) => F x.1 y.1 t x.2 y.2) T := by
  have hc : ContinuousOn (fun p : (I × I) × (ℝ × ℂ × ℂ) =>
      F p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (univ ×ˢ (Ioi 0 ×ˢ univ)) := by
    apply continuousOn_prod_of_discrete_left.mpr
    intro ij
    simpa only [mem_prod, mem_univ, true_and] using hF ij.1 ij.2
  intro δ hδ
  exact hc.comp (show ContinuousOn
    (fun p : ℝ × (I × ℂ) × (I × ℂ) =>
      ((p.2.1.1, p.2.2.1), (p.1, p.2.1.2, p.2.2.2)))
    (heatPositiveTimeStrip δ T) from by fun_prop)
    (fun p hp => ⟨mem_univ _, hδ.trans_le hp.1, mem_univ _⟩)

theorem complexFibreFrozenResidualCountedChartKernel_stripContinuous (T : ℝ) :
    HeatKernelStripContinuous E T := by
  unfold complexFibreFrozenResidualCountedChartKernel
  exact heatKernelStripContinuous_counted_of_entries
    (complexFibreFrozenResidualChartKernel C σ hSmooth L P A H)
    (continuousOn_complexFibreFrozenResidualChartKernel C σ hSmooth L P A H) T

theorem complexFibreFrozenResidualSeries_stripContinuous : HeatKernelStripContinuous Φ τ := by
  have he := complexFibreFrozenResidualCounted_envelope C σ hSmooth L P A H
  have ht := complexFibreFrozenResidualResolventTime_le_one C σ hSmooth L P A H
  have he' : MeasureHeatKernelEnvelope μ E
      (heatResidualProfile (complexFibreFrozenResidualEnvelopeConstant C σ hSmooth L P A H) 0) τ :=
    ⟨he.measurable, fun u hu huτ => he.nonneg u hu (huτ.trans ht),
      fun u hu huτ => he.row_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.column_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.row_mass u hu (huτ.trans ht),
      fun u hu huτ => he.column_mass u hu (huτ.trans ht),
      fun u hu huτ => he.sup_bound u hu (huτ.trans ht)⟩
  exact heatKernelStripContinuous_residualSum μ
    (complexFibreFrozenResidualEnvelopeConstant_pos C σ hSmooth L P A H).le he'
    ((complexFibreFrozenResidualResolventTime_small C σ hSmooth L P A H τ le_rfl).trans_lt (by norm_num))
    (complexFibreFrozenResidualCountedChartKernel_stripContinuous C σ hSmooth L P A H τ)
    (complexFibreFrozenResidualCountedSupport_measurable C σ hSmooth L P)
    (complexFibreFrozenResidualCountedSupport_finite C σ hSmooth L P)
    (complexFibreFrozenResidualCountedChartKernel_sourceSupport C σ hSmooth L P A H τ)

theorem complexFibreFrozenResidualSeries_source_zero (i j : P.frames) (t : ℝ)
    {y : ℂ} (hy : y ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (x : ℂ) :
    Φ t (i, x) (j, y) = 0 :=
  measureHeatResidualSum_source_zero μ E (j, y)
    (fun s z => complexFibreFrozenResidualChartKernel_source_zero C σ hSmooth L P A H z.1 j s hy z.2)
    t (i, x)

theorem complexFibreFrozenResidualSeries_target_zero (i j : P.frames) (t : ℝ)
    {x : ℂ} (hx : x ∉ complexFibreFrozenResidualPlaneSupport C σ hSmooth L P) (y : ℂ) :
    Φ t (i, x) (j, y) = 0 :=
  measureHeatResidualSum_target_zero μ E (i, x)
    (fun s z => complexFibreFrozenResidualChartKernel_target_zero_of_notMem_planeSupport C σ hSmooth L P A H i z.1 s hx z.2)
    t (j, y)

end ArithCoh.Archimedean
