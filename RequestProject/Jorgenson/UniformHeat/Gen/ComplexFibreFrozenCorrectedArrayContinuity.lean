module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! The actual corrected array acts continuously on every array input at
positive time. Receiving it gives a genuine original-carrier trajectory
whose prescribed value at zero is the proved initial multiplier R M u. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

private theorem continuous_received_array_compact_schur_strip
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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedArrayContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedArrayContinuityIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance correctedArrayContinuityIndexTopology : TopologicalSpace P.frames := ⊥
local instance correctedArrayContinuityIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩
attribute [local instance 101] secondCountableTopologyEither_of_left

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "Spt" => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "Qa" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P

theorem complexFibreFrozenCorrectedArray_continuousOn_interval
    (u : P.frames → ChartL2) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t => Qa t u - Correction t u) (Icc δ τ) := by
  classical
  let S (t : Icc δ τ) : L2SchurKernel μ μ :=
    complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED t
      (hδ.trans_le t.property.1) t.property.2
  have hkernel : ∀ t : Icc δ τ, (S t).kernel = Hcorr t :=
    fun t => complexFibreFrozenCorrectedCountedSchur_kernel C σ hSmooth L P A H ED t
      (hδ.trans_le t.property.1) t.property.2
  have hc : Continuous (fun t : Icc δ τ => finiteChartSchurOperator P.frames (S t) u) :=
    continuous_received_array_compact_schur_strip P.frames Hcorr τ
      (complexFibreFrozenCorrectedCountedKernel_stripContinuous C σ hSmooth L P A H ED)
      hδ S hkernel Spt (complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P)
      (fun i j t y hy x => complexFibreFrozenCorrectedCountedKernel_source_zero_of_notMem_planeSupport
        C σ hSmooth L P A H i j t hy x)
      (fun i j t x hx y => complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
        C σ hSmooth L P A H i j t hx y) u
  apply continuousOn_iff_continuous_restrict.mpr
  convert hc using 1
  funext t
  change Qa t u - Correction t u = finiteChartSchurOperator P.frames (S t) u
  have heq := congrArg
    (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => T u)
    (complexFibreFrozenCorrectedArray_eq_counted_comp C σ hSmooth L P A H ED t
      (hδ.trans_le t.property.1) t.property.2)
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    finiteChartSchurOperator_counted_factorization, S] using heq

theorem complexFibreFrozenCorrectedArray_continuousOn
    (u : P.frames → ChartL2) :
    ContinuousOn (fun t => Qa t u - Correction t u) (Ioc 0 τ) := by
  intro t ht
  have hc := complexFibreFrozenCorrectedArray_continuousOn_interval C σ hSmooth L P A H ED u
    (half_pos ht.1) t ⟨(half_lt_self ht.1).le, ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hsτ
  exact ⟨hs.le, hsτ.2⟩

theorem complexFibreFrozenCorrectedReceivedArray_continuousOn
    (u : P.frames → ChartL2) :
    ContinuousOn (fun t => R (Qa t u - Correction t u)) (Ioc 0 τ) :=
  (R).continuous.comp_continuousOn
    (complexFibreFrozenCorrectedArray_continuousOn C σ hSmooth L P A H ED u)

theorem complexFibreFrozenCorrectedReceivedArrayTrajectory_continuousOn
    (u : P.frames → ChartL2) :
    ContinuousOn
      (fun t : ℝ => if t = 0 then R (M u) else R (Qa t u - Correction t u))
      (Icc 0 τ) := by
  let w : ℝ → ComplexFibreLineL2 C σ hSmooth L P A H :=
    fun t => if t = 0 then R (M u) else R (Qa t u - Correction t u)
  have hp : ContinuousOn w (Ioc 0 τ) := by
    apply (complexFibreFrozenCorrectedReceivedArray_continuousOn C σ hSmooth L P A H ED u).congr
    intro t ht
    simp only [w, if_neg (ne_of_gt ht.1)]
  have hz : ContinuousWithinAt w (Ioi 0) 0 := by
    have he : w =ᶠ[𝓝[>] (0 : ℝ)] fun t => R (Qa t u - Correction t u) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : (0 : ℝ) < t := ht
      simp only [w, if_neg (ne_of_gt htpos)]
    have h := (tendsto_complexFibreFrozenCorrectedReceivedArray C σ hSmooth L P A H ED u).congr' he.symm
    simpa only [ContinuousWithinAt, w, if_pos rfl] using h
  intro t ht
  change ContinuousWithinAt w (Icc 0 τ) t
  by_cases hzero : t = 0
  · subst t
    apply hz.insert.mono
    intro s hs
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · exact Or.inr (lt_of_le_of_ne hs.1 (Ne.symm hs0))
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    apply (hp t ⟨htpos, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htpos), self_mem_nhdsWithin] with s hs hsτ
    exact ⟨hs, hsτ.2⟩

end ArithCoh.Archimedean.UHG