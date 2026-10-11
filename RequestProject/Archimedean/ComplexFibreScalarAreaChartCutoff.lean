module

public import RequestProject.Archimedean.ComplexFibreScalarAreaChartPullback
public import RequestProject.Archimedean.L2WeightedMeasureMultiplier

/-!
# Literal unweighted chart cutoffs of actual scalar area L2 classes

The genuine partition cutoff times the inverse-chart pullback is a bounded
map from the full scalar area L2 space to plane L2. The proof uses the actual
positive area lower bound on the partition compact and the actual inequality
0 ≤ chi ≤ 1. The value is the literal product on volume-a.e. representatives,
including points where the weighted chart measure vanishes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology NNReal ENNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarAreaChartCutoffPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAreaChartCutoffPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAreaChartCutoffPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The supported area density, with its proved nonnegativity in the type. -/
def complexFibreSupportedAreaNNRealDensity (i : P.frames) (z : ℂ) : ℝ≥0 :=
  ⟨complexFibreSupportedAreaDensity C σ hSmooth O P A i z,
    complexFibreSupportedAreaDensity_nonneg C σ hSmooth O P A i z⟩

theorem complexFibreSupportedAreaNNRealDensity_measurable (i : P.frames) :
    Measurable (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i) :=
  (complexFibreSupportedAreaDensity_continuous C σ hSmooth O P A i).measurable.subtype_mk

/-- Restriction is redundant only because the actual density is zero off
its original target; this does not assert a globally measurable inverse chart. -/
theorem complexFibreChartAreaMeasure_eq_withDensity (i : P.frames) :
    complexFibreChartAreaMeasure C σ hSmooth O P A i =
      volume.withDensity (fun z =>
        (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ≥0∞)) := by
  classical
  rw [complexFibreChartAreaMeasure,
    ← withDensity_indicator
      (complexFibreLineFrameChart C σ hSmooth O i.val).open_target.measurableSet]
  congr 1
  funext z
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
  · rw [indicator_of_mem hz]
    exact ENNReal.ofReal_eq_coe_nnreal
      (complexFibreSupportedAreaDensity_nonneg C σ hSmooth O P A i z)
  · rw [indicator_of_notMem hz]
    have hd := complexFibreSupportedAreaDensity_eq_zero C σ hSmooth O P A i hz
    have hzero : complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z = 0 := by
      apply Subtype.ext
      exact hd
    rw [hzero, ENNReal.coe_zero]

/-- The inverse chart remains a.e. measurable for the equal whole-plane
weighted measure, irrespective of its values off the target. -/
theorem complexFibreScalarAreaPlaneInverse_aemeasurable (i : P.frames) :
    AEMeasurable (complexFibreLineFrameChart C σ hSmooth O i.val).symm
      (volume.withDensity (fun z =>
        (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ≥0∞))) := by
  rw [← complexFibreChartAreaMeasure_eq_withDensity C σ hSmooth P A i]
  exact complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i

theorem complexFibreScalarAreaPlanePushforward_le (i : P.frames) :
    Measure.map (complexFibreLineFrameChart C σ hSmooth O i.val).symm
        (volume.withDensity (fun z =>
          (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ≥0∞))) ≤
      complexFibreGlobalAreaMeasure C σ hSmooth O P A := by
  rw [← complexFibreChartAreaMeasure_eq_withDensity C σ hSmooth P A i]
  exact complexFibreChartAreaPushforward_le_global C σ hSmooth P A i

/-- The positive area lower bound is proved on the genuine partition compact. -/
theorem exists_complexFibreScalarArea_patch_lower (i : P.frames) :
    ∃ δ > 0, ∀ z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i,
      δ ≤ A.weight i.val z := by
  have hsub := complexFibrePartitionChartCompact_subset C σ hSmooth O P i
  exact (complexFibrePartitionChartCompact_isCompact C σ hSmooth O P i).exists_forall_le'
    ((A.smooth i.val).continuousOn.mono hsub)
    (fun z hz => A.positive i.val z (hsub hz))

/-- Squared cutoff is dominated by a constant times the actual density,
even on the zero-density locus. -/
theorem exists_complexFibreScalarAreaCutoff_bound (i : P.frames) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
      ‖(complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ)‖ ^ 2 ≤
        B * (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ) := by
  obtain ⟨δ, hδ, hlower⟩ := exists_complexFibreScalarArea_patch_lower C σ hSmooth P A i
  have hratio : 0 ≤ 1 / δ := le_of_lt (one_div_pos.mpr hδ)
  refine ⟨1 / δ, hratio, ?_⟩
  intro z
  have hχ := complexFibrePartitionChartWeight_nonneg C σ hSmooth O P i z
  rw [Complex.norm_real, Real.norm_of_nonneg hχ]
  change complexFibrePartitionChartWeight C σ hSmooth O P i z ^ 2 ≤
    (1 / δ) * (complexFibrePartitionChartWeight C σ hSmooth O P i z * A.weight i.val z)
  by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i
  · have hχone := complexFibrePartitionChartWeight_le_one C σ hSmooth O P i z
    calc
      _ ≤ complexFibrePartitionChartWeight C σ hSmooth O P i z := by nlinarith
      _ = (1 / δ) * (complexFibrePartitionChartWeight C σ hSmooth O P i z * δ) := by
        field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hlower z hz) hχ) hratio
  · have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz
        (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, le_refl]

def complexFibreScalarAreaCutoffBound (i : P.frames) : ℝ :=
  (exists_complexFibreScalarAreaCutoff_bound C σ hSmooth P A i).choose

theorem complexFibreScalarAreaCutoffBound_nonneg (i : P.frames) :
    0 ≤ complexFibreScalarAreaCutoffBound C σ hSmooth P A i :=
  (exists_complexFibreScalarAreaCutoff_bound C σ hSmooth P A i).choose_spec.1

theorem complexFibreScalarAreaCutoffBound_spec (i : P.frames) (z : ℂ) :
    ‖(complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ)‖ ^ 2 ≤
      complexFibreScalarAreaCutoffBound C σ hSmooth P A i *
        (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ) :=
  (exists_complexFibreScalarAreaCutoff_bound C σ hSmooth P A i).choose_spec.2 z

/-- Direct pullback into the equal weighted whole-plane measure. -/
def complexFibreScalarAreaPlanePullback (i : P.frames) :
    Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) →L[ℂ]
      Lp ℂ 2 (volume.withDensity (fun z =>
        (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ≥0∞))) :=
  l2DominatedPullbackCLM _ _
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
    (complexFibreScalarAreaPlaneInverse_aemeasurable C σ hSmooth P A i)
    (complexFibreScalarAreaPlanePushforward_le C σ hSmooth P A i)

/-- Multiplication by the genuine chi_i, from weighted chart L2 to plane L2. -/
def complexFibreScalarAreaCutoffMultiplier (i : P.frames) :
    Lp ℂ 2 (volume.withDensity (fun z =>
      (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i z : ℝ≥0∞))) →L[ℂ]
        Lp ℂ 2 (volume : Measure ℂ) :=
  weightedL2MulCLM volume
    (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i)
    (complexFibreSupportedAreaNNRealDensity_measurable C σ hSmooth P A i)
    (fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ))
    (Complex.continuous_ofReal.comp
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth O P i).continuous).measurable
    (complexFibreScalarAreaCutoffBound C σ hSmooth P A i)
    (complexFibreScalarAreaCutoffBound_nonneg C σ hSmooth P A i)
    (complexFibreScalarAreaCutoffBound_spec C σ hSmooth P A i)

/-- The actual unweighted cutoff, defined on the full scalar area L2 space. -/
def complexFibreScalarAreaChartCutoff (i : P.frames) :
    Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) →L[ℂ]
      Lp ℂ 2 (volume : Measure ℂ) :=
  (complexFibreScalarAreaCutoffMultiplier C σ hSmooth P A i).comp
    (complexFibreScalarAreaPlanePullback C σ hSmooth P A i)

/-- The representative formula is volume-a.e., not merely weighted-a.e. -/
theorem complexFibreScalarAreaChartCutoff_ae (i : P.frames)
    (f : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)) :
    complexFibreScalarAreaChartCutoff C σ hSmooth P A i f =ᵐ[volume]
      fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        f ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  have hp := l2DominatedPullbackCLM_ae _ _
    (complexFibreLineFrameChart C σ hSmooth O i.val).symm
    (complexFibreScalarAreaPlaneInverse_aemeasurable C σ hSmooth P A i)
    (complexFibreScalarAreaPlanePushforward_le C σ hSmooth P A i) f
  have hm := weightedL2MulCLM_ae volume
    (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i)
    (complexFibreSupportedAreaNNRealDensity_measurable C σ hSmooth P A i)
    (fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ))
    (Complex.continuous_ofReal.comp
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth O P i).continuous).measurable
    (complexFibreScalarAreaCutoffBound C σ hSmooth P A i)
    (complexFibreScalarAreaCutoffBound_nonneg C σ hSmooth P A i)
    (complexFibreScalarAreaCutoffBound_spec C σ hSmooth P A i)
    (complexFibreScalarAreaPlanePullback C σ hSmooth P A i f)
  exact hm.trans (weightedL2Mul_congr_ae volume
    (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i)
    (complexFibreSupportedAreaNNRealDensity_measurable C σ hSmooth P A i)
    (fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ))
    (complexFibreScalarAreaCutoffBound C σ hSmooth P A i)
    (complexFibreScalarAreaCutoffBound_spec C σ hSmooth P A i) hp)

/-- The original smooth scalar has its literal cutoff value. -/
theorem complexFibreScalarAreaChartCutoff_ofSmooth_ae (i : P.frames)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarAreaChartCutoff C σ hSmooth P A i
        (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) =ᵐ[volume]
      fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) := by
  have hp := complexFibreScalarAreaChart_ae_of_ae C σ hSmooth P A i
    (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f)
  rw [complexFibreChartAreaMeasure_eq_withDensity C σ hSmooth P A i] at hp
  exact (complexFibreScalarAreaChartCutoff_ae C σ hSmooth P A i _).trans
    (weightedL2Mul_congr_ae volume
      (complexFibreSupportedAreaNNRealDensity C σ hSmooth P A i)
      (complexFibreSupportedAreaNNRealDensity_measurable C σ hSmooth P A i)
      (fun z => (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ))
      (complexFibreScalarAreaCutoffBound C σ hSmooth P A i)
      (complexFibreScalarAreaCutoffBound_spec C σ hSmooth P A i) hp)

/-- The actual localization has the original compact support, in the a.e. sense. -/
theorem complexFibreScalarAreaChartCutoff_support (i : P.frames)
    (f : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarAreaChartCutoff C σ hSmooth P A i f z = 0 := by
  filter_upwards [complexFibreScalarAreaChartCutoff_ae C σ hSmooth P A i f] with z hz hout
  have hzero : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hout
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i ht))
  simp only [hz, hzero, Complex.ofReal_zero, zero_mul]

end ArithCoh.Archimedean
