module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarLocalization
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-! Exact cancellation of the original completed scalar partition error. -/
@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology Distributions
namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false
variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreDbarCutoffCancellation (i : P.frames)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    let c := complexFibrePartitionComplexWeightTest 𝔛 P i
    let d := chartDbar _ c
    let Kc := complexFibrePartitionChartCompact 𝔛 P i
    let hK := complexFibrePartitionChartCompact_isCompact 𝔛 P i
    chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreLineL2DbarError 𝔛 P A H i f) =
    chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f i) := by
  dsimp only
  let c := complexFibrePartitionComplexWeightTest 𝔛 P i
  let d := chartDbar _ c
  let Kc := complexFibrePartitionChartCompact 𝔛 P i
  let hK := complexFibrePartitionChartCompact_isCompact 𝔛 P i
  let M0 := (chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn).comp
    (complexFibreLineL2DbarError 𝔛 P A H i)
  let M1 := (chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn).comp
    ((ContinuousLinearMap.proj i).comp
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H))
  change M0 f = M1 f
  apply (complexFibreLineL2Embedding_denseRange 𝔛 P A H).induction_on
    (p := fun f => M0 f = M1 f) f
  · exact isClosed_eq M0.continuous M1.continuous
  · intro s
    change chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreLineL2DbarError 𝔛 P A H i
        (complexFibreLineL2Embedding 𝔛 P A H s)) =
      chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
        (complexFibreLineL2FiniteCoordinates 𝔛 P A H
          (complexFibreLineL2Embedding 𝔛 P A H s) i)
    rw [complexFibreLineL2DbarError_ofSmooth, complexFibreLineL2FiniteCoordinates_coe]
    let e := complexFibrePartitionDbarErrorTest 𝔛 P i
      (complexFibreLineEnergySectionEquiv 𝔛 P A H s)
    let q := complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreLineEnergySectionEquiv 𝔛 P A H s)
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
      change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) *
        (d z * _) = d z * (complexFibrePartitionChartWeight 𝔛 P i z • _)
      rw [Complex.real_smul]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul, zero_mul]

/-- Pointwise cancellation on each positive partition region, for every actual
completed section. No compatibility equation is supplied as an input. -/
theorem complexFibreDbarCutoffCancellation_ae (i : P.frames)
    (f : ComplexFibreLineL2 𝔛 P A H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest 𝔛 P i z ≠ 0 →
      complexFibrePartitionComplexWeightTest 𝔛 P i z *
        complexFibreLineL2DbarError 𝔛 P A H i f z =
      chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        complexFibreLineL2FiniteCoordinates 𝔛 P A H f i z := by
  let c := complexFibrePartitionComplexWeightTest 𝔛 P i
  let d := chartDbar _ c
  let Kc := complexFibrePartitionChartCompact 𝔛 P i
  let hK := complexFibrePartitionChartCompact_isCompact 𝔛 P i
  have he := complexFibreDbarCutoffCancellation 𝔛 P A H i f
  dsimp only at he
  have hl := coeFn_chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
    (complexFibreLineL2DbarError 𝔛 P A H i f)
  have hr := coeFn_chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H f i)
  rw [he] at hl
  filter_upwards [hl.symm.trans hr] with z hz hc
  have hmem : z ∈ Kc := complexFibrePartitionChartWeight_tsupport 𝔛 P i
    (subset_tsupport _ (by
      change complexFibrePartitionChartWeight 𝔛 P i z ≠ 0
      intro hzero
      apply hc
      change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]))
  simpa only [indicator_of_mem hmem] using hz

end ArithCoh.Archimedean.AtlasPort