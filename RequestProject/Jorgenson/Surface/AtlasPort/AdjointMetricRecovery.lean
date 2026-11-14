module

public import RequestProject.Jorgenson.Surface.AtlasPort.FormAdjointCutoff
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteFormEquivalence
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-!
# Exact recovery of form coordinates from metric-weighted adjoint localization

The coordinate projections are the existing finite coordinates on the genuine
integrated form completion. Their compact support survives completion, and the
actual metric cutoff is multiplication by the original Hermitian coefficient.
Positivity on the chart compact supplies a bounded reciprocal multiplier which
recovers every completed coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The actual ith finite coordinate on the integrated form Hilbert space. -/
def complexFibreFormL2CoordinateProjection (i : P.frames) :
    ComplexFibreFormL2 𝔛 P H →L[ℂ] ChartL2 :=
  (ContinuousLinearMap.proj i).comp
    (complexFibreFormL2FiniteCoordinates 𝔛 P H)

theorem complexFibreFormL2CoordinateProjection_apply (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    complexFibreFormL2CoordinateProjection 𝔛 P H i η =
      complexFibreFormL2FiniteCoordinates 𝔛 P H η i := rfl

/-- This is also projection from the concrete finite-carrier equivalence. -/
theorem complexFibreFormL2CoordinateProjection_equivalence (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    complexFibreFormL2CoordinateProjection 𝔛 P H i η =
      (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H η).val i := by
  rw [complexFibreIntegratedFiniteFormEquivalence_coordinates]
  rfl

theorem complexFibreFormL2CoordinateProjection_ofSmooth (i : P.frames)
    (η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreFormL2CoordinateProjection 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H η) =
      chartTestL2 (complexFibrePartitionFormTest 𝔛 P i η) := by
  rw [complexFibreFormL2CoordinateProjection_equivalence,
    complexFibreIntegratedFiniteFormEquivalence_ofSmooth]
  rfl

theorem complexFibreFormL2CoordinateProjection_ofSmooth_ae (i : P.frames)
    (η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    (complexFibreFormL2CoordinateProjection 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H η) : ℂ → ℂ) =ᵐ[volume]
      fun z => complexFibrePartitionChartWeight 𝔛 P i z •
        complexFibreOriginalFormCoefficient 𝔛 η i.val z := by
  rw [complexFibreFormL2CoordinateProjection_ofSmooth]
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i η)]
    with z hz
  exact hz.trans (complexFibrePartitionFormTest_eq_weight_original 𝔛 P i η z)

/-- The support of the literal smooth coordinate persists on all completed forms. -/
theorem complexFibreFormL2CoordinateProjection_support (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2CoordinateProjection 𝔛 P H i η z = 0 := by
  apply (complexFibreSmoothFormToL2_denseRange 𝔛 P H).induction_on
    (p := fun η => ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact 𝔛 P i →
      complexFibreFormL2CoordinateProjection 𝔛 P H i η z = 0) η
  · exact (isClosed_chartL2_supported _
      (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed.measurableSet).preimage
        (complexFibreFormL2CoordinateProjection 𝔛 P H i).continuous
  · intro s
    rw [complexFibreFormL2CoordinateProjection_ofSmooth]
    filter_upwards [coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i s)]
      with z hz ht
    rw [hz]
    exact image_eq_zero_of_notMem_tsupport (fun hs => ht
      (complexFibrePartitionFormTest_tsupport 𝔛 P i s hs))

theorem complexFibreFormMetric_continuousOn_compact (i : P.frames) :
    ContinuousOn (fun z => (H.weight i.val z : ℂ))
      (complexFibrePartitionChartCompact 𝔛 P i) :=
  Complex.continuous_ofReal.comp_continuousOn
    ((H.smooth i.val).continuousOn.mono
      (complexFibrePartitionChartCompact_subset 𝔛 P i))

theorem complexFibreFormMetric_ne_zero_on_compact (i : P.frames)
    (z : ℂ) (hz : z ∈ complexFibrePartitionChartCompact 𝔛 P i) :
    (H.weight i.val z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (H.positive i.val z (complexFibrePartitionChartCompact_subset 𝔛 P i hz)).ne'

/-- The completed metric cutoff is exactly multiplication of its original
coordinate by the actual metric, truncated to the prescribed compact. -/
theorem complexFibreFormL2MetricCutoff_eq_multiplier (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    complexFibreFormL2MetricCutoff 𝔛 P H i η =
      chartL2CompactMultiplier (complexFibrePartitionChartCompact 𝔛 P i)
        (complexFibrePartitionChartCompact_isCompact 𝔛 P i)
        (fun z => (H.weight i.val z : ℂ))
        (complexFibreFormMetric_continuousOn_compact 𝔛 P H i)
        (complexFibreFormL2CoordinateProjection 𝔛 P H i η) := by
  apply (complexFibreSmoothFormToL2_denseRange 𝔛 P H).induction_on
    (p := fun η => complexFibreFormL2MetricCutoff 𝔛 P H i η =
      chartL2CompactMultiplier (complexFibrePartitionChartCompact 𝔛 P i)
        (complexFibrePartitionChartCompact_isCompact 𝔛 P i)
        (fun z => (H.weight i.val z : ℂ))
        (complexFibreFormMetric_continuousOn_compact 𝔛 P H i)
        (complexFibreFormL2CoordinateProjection 𝔛 P H i η)) η
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro s
    rw [complexFibreFormL2MetricCutoff_ofSmooth,
      complexFibreFormL2CoordinateProjection_ofSmooth]
    apply Lp.ext
    filter_upwards [coeFn_chartTestL2
        (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
          (complexFibrePartitionFormTest 𝔛 P i s)),
      coeFn_chartL2CompactMultiplier (complexFibrePartitionChartCompact 𝔛 P i)
        (complexFibrePartitionChartCompact_isCompact 𝔛 P i)
        (fun z => (H.weight i.val z : ℂ))
        (complexFibreFormMetric_continuousOn_compact 𝔛 P H i)
        (chartTestL2 (complexFibrePartitionFormTest 𝔛 P i s)),
      coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i s)]
      with z hcut hmult hcoord
    rw [hcut, hmult, hcoord, chartMulRealCoefficient_apply]
    by_cases hz : z ∈ complexFibrePartitionChartCompact 𝔛 P i
    · rw [indicator_of_mem hz, mul_comm]
    · have hzero : complexFibrePartitionFormTest 𝔛 P i s z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hz
          (complexFibrePartitionFormTest_tsupport 𝔛 P i s hs))
      simp only [indicator_of_notMem hz, hzero, zero_mul, mul_zero]

/-- Bounded multiplication by the reciprocal of the original positive metric
on the chart compact; no inverse or lower-bound data are supplied. -/
def complexFibreFormL2MetricRecovery (i : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier (complexFibrePartitionChartCompact 𝔛 P i)
    (complexFibrePartitionChartCompact_isCompact 𝔛 P i)
    (fun z => (H.weight i.val z : ℂ)⁻¹)
    ((complexFibreFormMetric_continuousOn_compact 𝔛 P H i).inv₀
      (complexFibreFormMetric_ne_zero_on_compact 𝔛 P H i))

theorem complexFibreFormL2MetricRecovery_ae (i : P.frames) (u : ChartL2) :
    complexFibreFormL2MetricRecovery 𝔛 P H i u =ᵐ[volume]
      fun z => (complexFibrePartitionChartCompact 𝔛 P i).indicator
        (fun w => (H.weight i.val w : ℂ)⁻¹) z * u z :=
  coeFn_chartL2CompactMultiplier _ _ _ _ u

/-- Recovery holds for every vector of the genuine integrated completion. -/
theorem complexFibreFormL2MetricRecovery_metricCutoff (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    complexFibreFormL2MetricRecovery 𝔛 P H i
      (complexFibreFormL2MetricCutoff 𝔛 P H i η) =
      complexFibreFormL2CoordinateProjection 𝔛 P H i η := by
  rw [complexFibreFormL2MetricCutoff_eq_multiplier]
  exact chartL2CompactMultiplier_inv_recover _ _ _
    (complexFibreFormMetric_continuousOn_compact 𝔛 P H i)
    (complexFibreFormMetric_ne_zero_on_compact 𝔛 P H i) _
    (complexFibreFormL2CoordinateProjection_support 𝔛 P H i η)

theorem complexFibreFormL2CoordinateProjection_recover (i : P.frames)
    (η : ComplexFibreFormL2 𝔛 P H) :
    complexFibreFormL2CoordinateProjection 𝔛 P H i η =
      complexFibreFormL2MetricRecovery 𝔛 P H i
        (complexFibreFormL2MetricCutoff 𝔛 P H i η) :=
  (complexFibreFormL2MetricRecovery_metricCutoff 𝔛 P H i η).symm

end ArithCoh.Archimedean.AtlasPort