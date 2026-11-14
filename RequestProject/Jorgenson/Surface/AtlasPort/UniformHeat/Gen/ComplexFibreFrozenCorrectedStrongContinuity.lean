module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Archimedean.ChartCompactSchurContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection

/-! Positive-time strong continuity of the literal corrected operator on
the original line-L2 carrier. The proof uses the actual compactly supported
corrected kernel and its already constructed counted Schur realization.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
private theorem continuous_finite_compact_schur_strip
    (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [TopologicalSpace I]
    (K : ℝ → (I × ℂ) → (I × ℂ) → ℂ) (T : ℝ)
    (hK : HeatKernelStripContinuous K T) {δ : ℝ} (hδ : 0 < δ)
    (S : Icc δ T → L2SchurKernel (finiteChartPlaneMeasure I) (finiteChartPlaneMeasure I))
    (hS : ∀ t, (S t).kernel = K t) (U : Set ℂ) (hU : IsCompact U)
    (hsource : ∀ i j t y, y ∉ U → ∀ x, K t (i, x) (j, y) = 0)
    (htarget : ∀ i j t x, x ∉ U → ∀ y, K t (i, x) (j, y) = 0)
    (u : I → ChartL2) : Continuous (fun t => finiteChartSchurOperator I (S t) u) := by
  classical
  have he (i j : I) : Continuous
      (fun t : Icc δ T => (finiteChartSchurKernelEntry I (S t) i j).operator (u j)) := by
    apply continuous_chartCompactSchur_apply
      (fun t : Icc δ T => finiteChartSchurKernelEntry I (S t) i j) (U := U) (V := U)
    · simp only [finiteChartSchurKernelEntry_kernel, hS]
      exact (hK δ hδ).comp_continuous
        (show Continuous (fun p : (Icc δ T) × ℂ × ℂ =>
          ((p.1 : ℝ), (i, p.2.1), (j, p.2.2))) from by fun_prop)
        (fun p => p.1.property)
    · exact hU
    · exact hU
    · intro t y hy x
      rw [finiteChartSchurKernelEntry_kernel, hS]
      exact hsource i j t y hy x
    · intro t x hx y
      rw [finiteChartSchurKernelEntry_kernel, hS]
      exact htarget i j t x hx y
  apply continuous_pi
  intro i
  simp only [finiteChartSchurOperator, finiteChartSchurMatrix_apply]
  exact continuous_finset_sum _ (fun j _ => he i j)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance correctedStrongIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance correctedStrongIndexTopology : TopologicalSpace P.frames := ⊥
local instance correctedStrongIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩
attribute [local instance 101] secondCountableTopologyEither_of_left

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel 𝔛 P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "Spt" => complexFibreFrozenResidualPlaneSupport 𝔛 P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H

theorem complexFibreFrozenCorrectedOperator_continuousOn_interval
    (f : ComplexFibreLineL2 𝔛 P A H) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t => complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f)
      (Icc δ τ) := by
  classical
  let S (t : Icc δ τ) : L2SchurKernel μ μ :=
    complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED t
      (hδ.trans_le t.property.1) t.property.2
  let u := complexFibreLineL2FiniteCoordinates 𝔛 P A H f
  have hkernel : ∀ t : Icc δ τ, (S t).kernel = Hcorr t :=
    fun t => complexFibreFrozenCorrectedCountedSchur_kernel 𝔛 P A H ED t
      (hδ.trans_le t.property.1) t.property.2
  have hc : Continuous (fun t : Icc δ τ => finiteChartSchurOperator P.frames (S t) u) :=
    continuous_finite_compact_schur_strip P.frames Hcorr τ
      (complexFibreFrozenCorrectedCountedKernel_stripContinuous 𝔛 P A H ED)
      hδ S hkernel Spt (complexFibreFrozenResidualPlaneSupport_isCompact 𝔛 P)
      (fun i j t y hy x => complexFibreFrozenCorrectedCountedKernel_source_zero_of_notMem_planeSupport
        𝔛 P A H i j t hy x)
      (fun i j t x hx y => complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
        𝔛 P A H i j t hx y) u
  have hr := (complexFibreFiniteChartSynthesis 𝔛 P A H).continuous.comp hc
  apply continuousOn_iff_continuous_restrict.mpr
  convert hr using 1
  funext t
  change complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f =
    complexFibreFiniteChartSynthesis 𝔛 P A H (finiteChartSchurOperator P.frames (S t) u)
  rw [complexFibreFrozenCorrectedOperator_eq_counted_comp 𝔛 P A H ED t
    (hδ.trans_le t.property.1) t.property.2]
  simp only [ContinuousLinearMap.comp_apply, finiteChartSchurOperator_counted_factorization, S, u]

theorem complexFibreFrozenCorrectedOperator_continuousOn
    (f : ComplexFibreLineL2 𝔛 P A H) :
    ContinuousOn (fun t => complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f)
      (Ioc 0 τ) := by
  intro t ht
  have hc := complexFibreFrozenCorrectedOperator_continuousOn_interval 𝔛 P A H ED f
    (half_pos ht.1) t ⟨(half_lt_self ht.1).le, ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hsτ
  exact ⟨hs.le, hsτ.2⟩

end ArithCoh.Archimedean.AtlasPort.UHG