module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointLocalization
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-!
# Actual cancellation of the adjoint partition error

For every completed form, chi times its adjoint cutoff error equals partial
chi times its metric cutoff. This exact completed identity is what permits
local division by a nonzero partition weight in the weak regularity argument.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance adjointCancellationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Literal error cancellation holds on every vector of the actual completion. -/
theorem complexFibreAdjointCutoffCancellation (i : P.frames)
    (η : ComplexFibreFormL2 C σ hSmooth L P H) :
    let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
    let d := chartDpartial _ c
    let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
    let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
    chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η) =
    chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
      (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η) := by
  dsimp only
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let d := chartDpartial _ c
  let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
  let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
  let M0 := (chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn).comp
    (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i)
  let M1 := (chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn).comp
    (complexFibreFormL2MetricCutoff C σ hSmooth L P H i)
  change M0 η = M1 η
  apply (complexFibreSmoothFormToL2_denseRange C σ hSmooth L P H).induction_on
    (p := fun η => M0 η = M1 η) η
  · exact isClosed_eq M0.continuous M1.continuous
  · intro s
    change chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
      (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
        (complexFibreSmoothFormToL2 C σ hSmooth L P H s)) =
      chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H s))
    apply Lp.ext
    have hmetricAE :
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H s) : ℂ → ℂ) =ᵐ[volume]
        fun z => (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          complexFibreOriginalFormCoefficient C σ hSmooth L s i.val z *
            (H.weight i.val z : ℂ) := by
      rw [complexFibreFormL2MetricCutoff_ofSmooth]
      filter_upwards [coeFn_chartTestL2
        (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
          (complexFibrePartitionFormTest C σ hSmooth L P i s))] with z hz
      rw [hz, chartMulRealCoefficient_apply,
        complexFibrePartitionFormTest_eq_weight_original, Complex.real_smul]
    filter_upwards [coeFn_chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
        (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H s)),
      coeFn_chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
        (complexFibreFormL2MetricCutoff C σ hSmooth L P H i
          (complexFibreSmoothFormToL2 C σ hSmooth L P H s)),
      complexFibreFormL2AdjointCutoffError_ofSmooth_ae C σ hSmooth L P H i s, hmetricAE]
      with z hleft hright herr hmetric
    rw [hleft, hright, herr, hmetric]
    by_cases hz : z ∈ Kc
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
        (d z * (H.weight i.val z : ℂ) *
          complexFibreOriginalFormCoefficient C σ hSmooth L s i.val z) = _
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul, zero_mul]

/-- The completed partition-error identity holds for the actual L² representatives. -/
theorem complexFibreAdjointCutoffCancellation_ae (i : P.frames)
    (η : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z *
        complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η z =
      chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z *
        complexFibreFormL2MetricCutoff C σ hSmooth L P H i η z := by
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let d := chartDpartial _ c
  let Kc := complexFibrePartitionChartCompact C σ hSmooth L P i
  let hK := complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i
  have he := complexFibreAdjointCutoffCancellation C σ hSmooth L P H i η
  dsimp only at he
  have hl := coeFn_chartL2CompactMultiplier Kc hK c c.contDiff.continuous.continuousOn
    (complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η)
  have hr := coeFn_chartL2CompactMultiplier Kc hK d d.contDiff.continuous.continuousOn
    (complexFibreFormL2MetricCutoff C σ hSmooth L P H i η)
  rw [he] at hl
  have h := hl.symm.trans hr
  filter_upwards [h, complexFibreFormL2AdjointCutoffError_support C σ hSmooth L P H i η,
    complexFibreFormL2MetricCutoff_support C σ hSmooth L P H i η] with z hz hE hU
  by_cases hmem : z ∈ Kc
  · simpa only [indicator_of_mem hmem] using hz
  · rw [hE hmem, hU hmem, mul_zero, mul_zero]

/-- On the open set where the actual partition weight is nonzero, the
cutoff error is the explicit logarithmic-derivative multiple of the input. -/
theorem complexFibreAdjointCutoffError_ratio_ae (i : P.frames)
    (η : ComplexFibreFormL2 C σ hSmooth L P H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest C σ hSmooth L P i z ≠ 0 →
      complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η z =
        (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i) z /
          complexFibrePartitionComplexWeightTest C σ hSmooth L P i z) *
          complexFibreFormL2MetricCutoff C σ hSmooth L P H i η z := by
  filter_upwards [complexFibreAdjointCutoffCancellation_ae C σ hSmooth L P H i η]
    with z he hc
  apply (mul_left_cancel₀ hc)
  rw [he]
  field_simp

end ArithCoh.Archimedean
