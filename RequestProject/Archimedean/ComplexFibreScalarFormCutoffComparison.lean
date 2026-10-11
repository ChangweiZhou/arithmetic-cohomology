module

public import RequestProject.Archimedean.ComplexFibreScalarFormCutoff
public import RequestProject.Archimedean.ChartL2CompactMultiplier

/-!
# Scalar form cutoff comparison with the genuine adjoint-localization maps

The actual unit norm identity cancels the original Hermitian coefficient.
Smooth agreement and the proved scalar-form density identify the genuine
scalar cutoff maps with conjugate-unit multiplication of the original metric
cutoff and cutoff-derivative error. These are coordinate comparisons only;
no weak PDE or smooth adjoint-domain membership is assumed or asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormCutoffComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

/-- Exact gauge cancellation uses the proved norm of the actual unit. -/
theorem complexFibreCanonicalUnitMetric_conjugate_cancel (i : P.frames) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target) (a b : ℂ) :
    star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
        ((a * ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ)) *
          (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z * b)) = a * b := by
  have hu : ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ) *
      (star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_one,
      Complex.normSq_eq_conj_mul_self, Complex.star_def] using
      congrArg (fun r : ℝ => (r : ℂ))
        (complexFibreCanonicalUnitWeight_unit_norm C σ hSmooth i.val z hz)
  calc
    _ = (((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ) *
        (star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z) *
          complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)) * (a * b) := by ring
    _ = a * b := by rw [hu, one_mul]

theorem complexFibreConjugateUnitCoefficient_continuousOn_partition (i : P.frames) :
    ContinuousOn (fun z => star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z))
      (complexFibrePartitionChartCompact C σ hSmooth O P i) :=
  ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val).continuousOn.mono
    (complexFibrePartitionChartCompact_subset C σ hSmooth O P i)).star

/-- Multiplication by the conjugate unit on the actual partition compact. -/
def complexFibreConjugateUnitChartMultiplier (i : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartL2CompactMultiplier
    (complexFibrePartitionChartCompact C σ hSmooth O P i)
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
    (fun z => star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z))
    (complexFibreConjugateUnitCoefficient_continuousOn_partition C σ hSmooth P i)

/-- The two actual constructions agree on every literal smooth scalar form. -/
theorem complexFibreScalarFormL2Cutoff_conjugate_metric_smooth (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i)
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha
        (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =
      complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreFormL2Cutoff C σ hSmooth O P H i
          (chartMulRealCoefficient ((H).weight i.val) ((H).smooth i.val) a)
          (V (complexFibreSmoothScalarFormToL2 C σ hSmooth P form))) := by
  let b := chartMulRealCoefficient ((H).weight i.val) ((H).smooth i.val) a
  have hb : tsupport b ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i :=
    (chartMulRealCoefficient_support ((H).weight i.val) ((H).smooth i.val) a).trans ha
  change complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha
      (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =
    complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
      (complexFibreFormL2Cutoff C σ hSmooth O P H i b
        (V (complexFibreSmoothScalarFormToL2 C σ hSmooth P form)))
  rw [complexFibreScalarUnitFormL2Equiv_ofSmooth,
    complexFibreFormL2Cutoff_ofSmooth C σ hSmooth O P H i b hb]
  apply Lp.ext
  filter_upwards [complexFibreScalarFormL2Cutoff_ofSmooth_ae C σ hSmooth P i a ha form,
    coeFn_chartL2CompactMultiplier
      (complexFibrePartitionChartCompact C σ hSmooth O P i)
      (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i)
      (fun z => star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z))
      (complexFibreConjugateUnitCoefficient_continuousOn_partition C σ hSmooth P i)
      (chartTestL2 (complexFibreFormCutoffTest C σ hSmooth O P i b
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form))),
    coeFn_chartTestL2 (complexFibreFormCutoffTest C σ hSmooth O P i b
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form))] with z hs hm ht
  unfold complexFibreConjugateUnitChartMultiplier
  rw [hs, hm, ht, complexFibreFormCutoffTest_eq_mul_original,
    complexFibreOriginalFormCoefficient_scalar]
  dsimp only [b]
  rw [chartMulRealCoefficient_apply]
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · rw [indicator_of_mem hz]
    exact (complexFibreCanonicalUnitMetric_conjugate_cancel C σ hSmooth P i z
      (complexFibrePartitionChartCompact_subset C σ hSmooth O P i hz) (a z)
      (complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val z)).symm
  · have hzero : a z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hz (ha ht))
    simp only [indicator_of_notMem hz, hzero, zero_mul]

/-- Actual smooth density extends the exact comparison to the full
original scalar-form Hilbert completion. -/
theorem complexFibreScalarFormL2Cutoff_conjugate_metric (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i) (form : F) :
    complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha form =
      complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreFormL2Cutoff C σ hSmooth O P H i
          (chartMulRealCoefficient ((H).weight i.val) ((H).smooth i.val) a) (V form)) := by
  apply (complexFibreSmoothScalarFormToL2_denseRange C σ hSmooth P).induction_on
    (p := fun form => complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha form =
      complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreFormL2Cutoff C σ hSmooth O P H i
          (chartMulRealCoefficient ((H).weight i.val) ((H).smooth i.val) a) (V form))) form
  · exact isClosed_eq (complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha).continuous
      ((complexFibreConjugateUnitChartMultiplier C σ hSmooth P i).continuous.comp
        ((complexFibreFormL2Cutoff C σ hSmooth O P H i
          (chartMulRealCoefficient ((H).weight i.val) ((H).smooth i.val) a)).continuous.comp
            (V).continuous))
  · exact complexFibreScalarFormL2Cutoff_conjugate_metric_smooth C σ hSmooth P i a ha

/-- The original partition test carries its actual compact support. -/
theorem complexFibreScalarFormPartitionTest_tsupport (i : P.frames) :
    tsupport (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) ⊆
      complexFibrePartitionChartCompact C σ hSmooth O P i :=
  (tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
    (complexFibrePartitionChartWeight C σ hSmooth O P i)).trans
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i)

theorem complexFibreScalarFormPartitionDpartialTest_tsupport (i : P.frames) :
    tsupport (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i)) ⊆
      complexFibrePartitionChartCompact C σ hSmooth O P i :=
  (chartDpartial_support _).trans (complexFibreScalarFormPartitionTest_tsupport C σ hSmooth P i)

/-- The actual scalar form coordinate chi_i alpha_i. -/
def complexFibreScalarFormL2PartitionCutoff (i : P.frames) : F →L[ℂ] ChartL2 :=
  complexFibreScalarFormL2Cutoff C σ hSmooth P i
    (complexFibrePartitionComplexWeightTest C σ hSmooth O P i)
    (complexFibreScalarFormPartitionTest_tsupport C σ hSmooth P i)

/-- The literal complementary-derivative cutoff error, with the existing
Wirtinger half unchanged. -/
def complexFibreScalarFormL2PartitionDpartialCutoff (i : P.frames) : F →L[ℂ] ChartL2 :=
  complexFibreScalarFormL2Cutoff C σ hSmooth P i
    (chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i))
    (complexFibreScalarFormPartitionDpartialTest_tsupport C σ hSmooth P i)

/-- Exact metric cancellation for the actual completed partition cutoff. -/
theorem complexFibreScalarFormL2PartitionCutoff_eq_conjugate_metric (i : P.frames) (form : F) :
    complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form =
      complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreFormL2MetricCutoff C σ hSmooth O P H i (V form)) :=
  complexFibreScalarFormL2Cutoff_conjugate_metric C σ hSmooth P i _
    (complexFibreScalarFormPartitionTest_tsupport C σ hSmooth P i) form

/-- Exact metric cancellation for the genuine completed adjoint cutoff error. -/
theorem complexFibreScalarFormL2PartitionDpartialCutoff_eq_conjugate_error
    (i : P.frames) (form : F) :
    complexFibreScalarFormL2PartitionDpartialCutoff C σ hSmooth P i form =
      complexFibreConjugateUnitChartMultiplier C σ hSmooth P i
        (complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i (V form)) :=
  complexFibreScalarFormL2Cutoff_conjugate_metric C σ hSmooth P i _
    (complexFibreScalarFormPartitionDpartialTest_tsupport C σ hSmooth P i) form

theorem complexFibreScalarFormL2PartitionCutoff_ofSmooth_ae (i : P.frames)
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i
        (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =ᵐ[volume]
      fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val z :=
  complexFibreScalarFormL2Cutoff_ofSmooth_ae C σ hSmooth P i _
    (complexFibreScalarFormPartitionTest_tsupport C σ hSmooth P i) form

theorem complexFibreScalarFormL2PartitionDpartialCutoff_ofSmooth_ae (i : P.frames)
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarFormL2PartitionDpartialCutoff C σ hSmooth P i
        (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =ᵐ[volume]
      fun z => chartDpartial _ (complexFibrePartitionComplexWeightTest C σ hSmooth O P i) z *
        complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val z :=
  complexFibreScalarFormL2Cutoff_ofSmooth_ae C σ hSmooth P i _
    (complexFibreScalarFormPartitionDpartialTest_tsupport C σ hSmooth P i) form

theorem complexFibreScalarFormL2PartitionCutoff_support (i : P.frames) (form : F) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarFormL2PartitionCutoff C σ hSmooth P i form z = 0 :=
  complexFibreScalarFormL2Cutoff_support C σ hSmooth P i _
    (complexFibreScalarFormPartitionTest_tsupport C σ hSmooth P i) form

theorem complexFibreScalarFormL2PartitionDpartialCutoff_support (i : P.frames) (form : F) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarFormL2PartitionDpartialCutoff C σ hSmooth P i form z = 0 :=
  complexFibreScalarFormL2Cutoff_support C σ hSmooth P i _
    (complexFibreScalarFormPartitionDpartialTest_tsupport C σ hSmooth P i) form

end ArithCoh.Archimedean
