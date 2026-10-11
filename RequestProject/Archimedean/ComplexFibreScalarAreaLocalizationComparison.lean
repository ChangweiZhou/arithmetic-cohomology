module

public import RequestProject.Archimedean.ComplexFibreScalarAreaChartCutoff
public import RequestProject.Archimedean.ComplexFibreAdjointScalarCutoff

/-!
# Actual scalar a.e. representatives of the original completed localization

The independently constructed scalar cutoff is multiplied by the actual
holomorphic unit coefficient on the original partition compact. Smooth
agreement and the proved full scalar L2 density identify this map with the
original completed finite coordinate. Consequently the original adjoint
scalar cutoff has a literal volume-a.e. formula for every actual scalar L2
class. The arbitrary area density A remains explicit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarAreaLocalizationComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAreaLocalizationComparisonPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAreaLocalizationComparisonPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)

/-- The actual holomorphic unit coefficient is continuous on the genuine
partition compact, without any canonical-chart-membership requirement. -/
theorem complexFibreCanonicalUnitCoefficient_continuousOn_partition (i : P.frames) :
    ContinuousOn (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val)
      (complexFibrePartitionChartCompact C σ hSmooth O P i) :=
  (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val).continuousOn.mono
    (complexFibrePartitionChartCompact_subset C σ hSmooth O P i)

/-- Multiplication by the actual original-frame unit coefficient, on the
original compact carrier. -/
def complexFibreScalarUnitChartMultiplier (i : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val)
    (complexFibreCanonicalUnitCoefficient_continuousOn_partition C σ hSmooth P i)

/-- The inverse of the actual scalar Hilbert isometry has the established
literal smooth value. -/
theorem complexFibreScalarAreaL2Equiv_symm_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    U (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) =
      complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) := by
  apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    complexFibreUnitLineScalarAreaL2Equiv_scalar]

/-- Exact smooth agreement with the independently specified direct cutoff. -/
theorem complexFibreLineL2FiniteCoordinates_scalar_smooth (i : P.frames)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
        (U (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)) i =
      complexFibreScalarUnitChartMultiplier C σ hSmooth P i
        (complexFibreScalarAreaChartCutoff C σ hSmooth P A i
          (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)) := by
  rw [complexFibreScalarAreaL2Equiv_symm_smooth,
    complexFibreLineL2FiniteCoordinates_coe, LinearEquiv.apply_symm_apply]
  change chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
    (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) = _
  apply Lp.ext
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)),
    coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val)
      (complexFibreCanonicalUnitCoefficient_continuousOn_partition C σ hSmooth P i)
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f)),
    complexFibreScalarAreaChartCutoff_ofSmooth_ae C σ hSmooth P A i f] with z ht hm hc
  unfold complexFibreScalarUnitChartMultiplier
  rw [ht, hm, hc, complexFibrePartitionCoefficientTest_eq_weight_original,
    Complex.real_smul]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz, complexFibreScalarOpenUnitCore_coefficient C σ hSmooth f
      i.val z (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz)]
    ring
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [indicator_of_notMem hz, hzero, Complex.ofReal_zero, zero_mul]

/-- Full scalar L2 density identifies the direct localization with the
existing original completed coordinate. No additional density is assumed. -/
theorem complexFibreLineL2FiniteCoordinates_scalar (i : P.frames) (f : E) :
    complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i =
      complexFibreScalarUnitChartMultiplier C σ hSmooth P i
        (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f) := by
  apply (complexFibreSmoothScalarToAreaL2_denseRange C σ hSmooth P A).induction_on
    (p := fun f => complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i =
      complexFibreScalarUnitChartMultiplier C σ hSmooth P i
        (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f)) f
  · exact isClosed_eq
      ((continuous_apply i).comp
        ((complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H).continuous.comp (U).continuous))
      ((complexFibreScalarUnitChartMultiplier C σ hSmooth P i).continuous.comp
        (complexFibreScalarAreaChartCutoff C σ hSmooth P A i).continuous)
  · exact complexFibreLineL2FiniteCoordinates_scalar_smooth C σ hSmooth P A i

/-- The genuine completed original line coordinate is literally chi_i u_i f
for every scalar a.e. class, measured against unweighted plane volume. -/
theorem complexFibreLineL2FiniteCoordinates_scalar_ae (i : P.frames) (f : E) :
    complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i =ᵐ[volume]
      fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
          f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  rw [complexFibreLineL2FiniteCoordinates_scalar]
  filter_upwards [coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val)
      (complexFibreCanonicalUnitCoefficient_continuousOn_partition C σ hSmooth P i)
      (complexFibreScalarAreaChartCutoff C σ hSmooth P A i f),
    complexFibreScalarAreaChartCutoff_ae C σ hSmooth P A i f] with z hm hc
  unfold complexFibreScalarUnitChartMultiplier
  rw [hm, hc]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz]
    ring
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [indicator_of_notMem hz, hzero, Complex.ofReal_zero, zero_mul]

/-- The actual original adjoint scalar cutoff has the literal A H chi u f
representative on the full actual scalar Hilbert space. -/
theorem complexFibreAdjointScalarCutoff_scalar_ae (i : P.frames) (f : E) :
    complexFibreAdjointScalarCutoff C σ hSmooth O P A H i (U f) =ᵐ[volume]
      fun z => ((A.weight i.val z * (complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℝ) : ℂ) *
        (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
          f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  rw [complexFibreAdjointScalarCutoff_apply]
  filter_upwards [complexFibreAdjointScalarCutoffMultiplier_ae C σ hSmooth O P A H i
      (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H (U f) i),
    complexFibreLineL2FiniteCoordinates_scalar_ae C σ hSmooth P A i f] with z hm hc
  rw [hm, hc]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz]
    ring
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [indicator_of_notMem hz, hzero, Complex.ofReal_zero, zero_mul, mul_zero]

end ArithCoh.Archimedean
