module

public import RequestProject.Archimedean.ComplexFibreIntegratedDbarLocalization
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-! Exact cancellation of the original completed scalar partition error. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance dbarCancellationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreDbarCutoffCancellation (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
    let d := chartDbar _ c
    let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
    let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
    chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreLineL2DbarError C σ hSmooth L P A H i f) =
    chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i) := by
  dsimp only
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let d := chartDbar _ c
  let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
  let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
  let M0 := (chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn).comp
    (complexFibreLineL2DbarError C σ hSmooth L P A H i)
  let M1 := (chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn).comp
    ((ContinuousLinearMap.proj i).comp
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H))
  change M0 f = M1 f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => M0 f = M1 f) f
  · exact isClosed_eq M0.continuous M1.continuous
  · intro s
    change chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreLineL2DbarError C σ hSmooth L P A H i
        (complexFibreLineL2Embedding C σ hSmooth L P A H s)) =
      chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
          (complexFibreLineL2Embedding C σ hSmooth L P A H s) i)
    rw [complexFibreLineL2DbarError_ofSmooth, complexFibreLineL2FiniteCoordinates_coe]
    let e := complexFibrePartitionDbarErrorTest C σ hSmooth L P i
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H s)
    let q := complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H s)
    change chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (chartTestL2 e) =
      chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn (chartTestL2 q)
    apply Lp.ext
    filter_upwards [coeFn_chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
        (chartTestL2 e),
      coeFn_chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
        (chartTestL2 q), coeFn_chartTestL2 e, coeFn_chartTestL2 q] with z hl hr he hq
    rw [hl, hr, he, hq]
    by_cases hz : z ∈ Kc
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
        (d z * _) = d z * (complexFibrePartitionChartWeight C σ hSmooth L P i z • _)
      rw [Complex.real_smul]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul, zero_mul]

/-- Pointwise cancellation on each positive partition region, for every actual
completed section. No compatibility equation is supplied as an input. -/
theorem complexFibreDbarCutoffCancellation_ae (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z ≠ 0 →
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z *
        complexFibreLineL2DbarError C σ hSmooth L P A H i f z =
      chartDbar _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i z := by
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let d := chartDbar _ c
  let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
  let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
  have he := complexFibreDbarCutoffCancellation C σ hSmooth L P A H i f
  dsimp only at he
  have hl := coeFn_chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
    (complexFibreLineL2DbarError C σ hSmooth L P A H i f)
  have hr := coeFn_chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i)
  rw [he] at hl
  filter_upwards [hl.symm.trans hr] with z hz hc
  have hmem : z ∈ Kc := complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i
    (subset_tsupport _ (by
      change complexFibrePartitionChartWeight C σ hSmooth L P i z ≠ 0
      intro hzero
      apply hc
      change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]))
  simpa only [indicator_of_mem hmem] using hz

end ArithCoh.Archimedean
