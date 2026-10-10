module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Archimedean.ChartCompactSchurContinuity

/-! Positive-time strong continuity of the literal corrected operator on
the original line-L2 carrier. The proof uses the actual compactly supported
corrected kernel and its already constructed counted Schur realization.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedStrongPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedStrongIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance correctedStrongIndexTopology : TopologicalSpace P.frames := ⊥
local instance correctedStrongIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩
attribute [local instance 101] secondCountableTopologyEither_of_left

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Q" => complexFibreFrozenCountedChartKernel C σ hSmooth L P A
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "Spt" => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

theorem complexFibreFrozenCorrectedCountedKernel_source_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ) {y : ℂ} (hy : y ∉ Spt) (x : ℂ) :
    Hcorr t (i,x) (j,y) = 0 := by
  have hQ (s : ℝ) (z : P.frames × ℂ) : Q s z (j,y) = 0 :=
    complexFibreFrozenChartKernel_source_zero_of_notMem_planeSupport
      C σ hSmooth L P A z.1 j s hy z.2
  have hE (s : ℝ) (z : P.frames × ℂ) : E s z (j,y) = 0 :=
    complexFibreFrozenResidualChartKernel_source_zero C σ hSmooth L P A H z.1 j s hy z.2
  have hp (n : ℕ) (s : ℝ) (z : P.frames × ℂ) :
      measureHeatLeftSignedResidual μ E n s z (j,y) = 0 := by
    simp only [measureHeatLeftSignedResidual,
      measureHeatLeftResidual_source_zero μ E (j,y) hE, mul_zero]
  have ht (n : ℕ) : measureHeatParametrixTerm μ Q E n t (i,x) (j,y) = 0 := by
    simp only [measureHeatParametrixTerm, measureHeatConvolution, spatialKernelCompose,
      hp, mul_zero, integral_zero]
  change Q t (i,x) (j,y) - ∑' n : ℕ, measureHeatParametrixTerm μ Q E n t (i,x) (j,y) = 0
  simp only [hQ, ht, tsum_zero, sub_self]

theorem complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
    (i j : P.frames) (t : ℝ) {x : ℂ} (hx : x ∉ Spt) (y : ℂ) :
    Hcorr t (i,x) (j,y) = 0 := by
  have hQ : ∀ s (z : P.frames × ℂ), Q s (i, x) z = 0 :=
    fun s z => complexFibreFrozenChartKernel_target_zero_of_notMem_planeSupport
      C σ hSmooth L P A i z.1 s hx z.2
  change measureHeatCorrectedKernel μ Q E t (i, x) (j, y) = 0
  exact measureHeatCorrectedKernel_target_zero μ Q E (x := (i, x)) hQ t (j, y)

theorem complexFibreFrozenCorrectedOperator_continuousOn_interval
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H t f)
      (Icc δ τ) := by
  classical
  let S (t : Icc δ τ) : L2SchurKernel μ μ :=
    complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t
      (hδ.trans_le t.property.1) t.property.2
  let u := complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f
  have hkernel : ∀ t : Icc δ τ, (S t).kernel = Hcorr t :=
    fun t => complexFibreFrozenCorrectedCountedSchur_kernel C σ hSmooth L P A H t
      (hδ.trans_le t.property.1) t.property.2
  have hc : Continuous (fun t : Icc δ τ => finiteChartSchurOperator P.frames (S t) u) :=
    continuous_finite_compact_schur_strip P.frames Hcorr τ
      (complexFibreFrozenCorrectedCountedKernel_stripContinuous C σ hSmooth L P A H)
      hδ S hkernel Spt (complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P)
      (fun i j t y hy x => complexFibreFrozenCorrectedCountedKernel_source_zero_of_notMem_planeSupport
        C σ hSmooth L P A H i j t hy x)
      (fun i j t x hx y => complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
        C σ hSmooth L P A H i j t hx y) u
  have hr := (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.comp hc
  apply continuousOn_iff_continuous_restrict.mpr
  convert hr using 1
  funext t
  change complexFibreFrozenCorrectedOperator C σ hSmooth L P A H t f =
    complexFibreFiniteChartSynthesis C σ hSmooth L P A H (finiteChartSchurOperator P.frames (S t) u)
  rw [complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H t
    (hδ.trans_le t.property.1) t.property.2]
  simp only [ContinuousLinearMap.comp_apply, finiteChartSchurOperator_counted_factorization, S, u]

theorem complexFibreFrozenCorrectedOperator_continuousOn
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    ContinuousOn (fun t => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H t f)
      (Ioc 0 τ) := by
  intro t ht
  have hc := complexFibreFrozenCorrectedOperator_continuousOn_interval C σ hSmooth L P A H f
    (half_pos ht.1) t ⟨(half_lt_self ht.1).le, ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hsτ
  exact ⟨hs.le, hsτ.2⟩

end ArithCoh.Archimedean
