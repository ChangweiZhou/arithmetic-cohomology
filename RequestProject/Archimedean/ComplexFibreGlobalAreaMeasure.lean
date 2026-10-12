module

public import RequestProject.Archimedean.ComplexFibreSmoothAreaDensity
public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A finite Borel area measure on the actual complex fibre

For explicitly chosen genuine partition `P` and smooth positive area density `A`,
we push the weighted restricted plane measures through the actual inverse charts
and add them. The inverse chart is only used with its proved almost-everywhere
measurability for the restricted weighted measure. No measurability of its
arbitrary values outside the chart target is assumed.

Compact coordinate supports prove finiteness. The nonnegative integral is
exactly the original partition-weighted chart sum. This construction does not
assert partition independence or identify this measure with Faltings' canonical
probability measure.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ENNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalAreaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance globalAreaPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

local instance globalAreaPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The actual chart-plane area density, extended by zero by the subordinate
partition factor. -/
def complexFibreSupportedAreaDensity
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight C σ hSmooth L P i z * A.weight i.val z

theorem complexFibreSupportedAreaDensity_eq_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    complexFibreSupportedAreaDensity C σ hSmooth L P A i z = 0 := by
  classical
  simp only [complexFibreSupportedAreaDensity, complexFibrePartitionChartWeight,
    if_neg hz, zero_mul]

theorem complexFibreSupportedAreaDensity_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedAreaDensity C σ hSmooth L P A i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
      (A.positive i.val z hz).le
  · rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz]

theorem complexFibreSupportedAreaDensity_continuous
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) :
    Continuous (complexFibreSupportedAreaDensity C σ hSmooth L P A i) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport (complexFibrePartitionChartWeight C σ hSmooth L P i)
  · have ht := complexFibrePartitionChartCompact_subset C σ hSmooth L P i
      (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i hz)
    exact (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous.continuousAt.mul
      ((A.smooth i.val).continuousOn.continuousAt
        ((complexFibreLineFrameChart C σ hSmooth L i.val).open_target.mem_nhds ht))
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change complexFibrePartitionChartWeight C σ hSmooth L P i y = 0 at hy
      simp only [complexFibreSupportedAreaDensity, hy, zero_mul])

theorem complexFibreSupportedAreaDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedAreaDensity C σ hSmooth L P A i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i).mul_right

theorem complexFibreSupportedAreaDensity_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) :
    Integrable (complexFibreSupportedAreaDensity C σ hSmooth L P A i) :=
  (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).integrable_of_hasCompactSupport
    (complexFibreSupportedAreaDensity_hasCompactSupport C σ hSmooth L P A i)

/-- Weighted Lebesgue measure, restricted to the genuine chart target before
pushing through the inverse chart. -/
def complexFibreChartAreaMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) : Measure ℂ :=
  (volume.restrict (complexFibreLineFrameChart C σ hSmooth L i.val).target).withDensity
    (fun z => ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z))

theorem complexFibreChartAreaInverse_aemeasurable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) :
    AEMeasurable (complexFibreLineFrameChart C σ hSmooth L i.val).symm
      (complexFibreChartAreaMeasure C σ hSmooth L P A i) := by
  let φ := complexFibreLineFrameChart C σ hSmooth L i.val
  exact (φ.symm.continuousOn.aemeasurable φ.open_target.measurableSet).mono'
    (withDensity_absolutelyContinuous _ _)

theorem complexFibreChartAreaMeasure_isFiniteMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames) :
    IsFiniteMeasure (complexFibreChartAreaMeasure C σ hSmooth L P A i) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (complexFibreSupportedAreaDensity_integrable C σ hSmooth L P A i).integrableOn
    (Eventually.of_forall (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i))]
  exact ENNReal.ofReal_ne_top

/-- The literal finite sum of inverse-chart pushforwards, on the Borel
sigma-algebra of the actual complex fibre. -/
def complexFibreGlobalAreaMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) : Measure (ComplexRationalPoint C σ) :=
  ∑ i : P.frames, Measure.map (complexFibreLineFrameChart C σ hSmooth L i.val).symm
    (complexFibreChartAreaMeasure C σ hSmooth L P A i)

theorem complexFibreGlobalAreaMeasure_isFiniteMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    IsFiniteMeasure (complexFibreGlobalAreaMeasure C σ hSmooth L P A) := by
  letI (i : P.frames) := complexFibreChartAreaMeasure_isFiniteMeasure C σ hSmooth L P A i
  unfold complexFibreGlobalAreaMeasure
  infer_instance

/-- Exact nonnegative integration against the original finite chart sum. -/
theorem complexFibreGlobalAreaMeasure_lintegral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∑ i : P.frames, ∫⁻ z : ℂ,
        ENNReal.ofReal (complexFibrePartitionChartWeight C σ hSmooth L P i z * A.weight i.val z) *
          F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  classical
  rw [complexFibreGlobalAreaMeasure, lintegral_finset_sum_measure]
  apply Finset.sum_congr rfl
  intro i _
  let φ := complexFibreLineFrameChart C σ hSmooth L i.val
  have hinv : AEMeasurable φ.symm (volume.restrict φ.target) :=
    φ.symm.continuousOn.aemeasurable φ.open_target.measurableSet
  rw [lintegral_map' hF.aemeasurable
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)]
  have hweight : AEMeasurable
      (fun z => ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z))
      (volume.restrict φ.target) :=
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal.aemeasurable.restrict
  have hpull : AEMeasurable (fun z => F (φ.symm z)) (volume.restrict φ.target) :=
    hF.comp_aemeasurable hinv
  change (∫⁻ z, F (φ.symm z) ∂(volume.restrict φ.target).withDensity
      (fun z => ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z))) =
    ∫⁻ z, ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z) *
      F (φ.symm z)
  calc
    _ = ∫⁻ z in φ.target,
        ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z) *
          F (φ.symm z) := lintegral_withDensity_eq_lintegral_mul₀ hweight hpull
    _ = _ := by
      apply setLIntegral_eq_of_support_subset
      intro z hz
      by_contra ht
      have hw := complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i ht
      exact (Function.mem_support.mp hz)
        (by simp only [hw, ENNReal.ofReal_zero, zero_mul])

/-- Total mass is the genuine sum of the nonnegative supported plane masses. -/
theorem complexFibreGlobalAreaMeasure_univ
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    complexFibreGlobalAreaMeasure C σ hSmooth L P A univ =
      ∑ i : P.frames, ∫⁻ z : ℂ,
        ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z) := by
  simpa only [lintegral_one, mul_one, complexFibreSupportedAreaDensity] using
    complexFibreGlobalAreaMeasure_lintegral C σ hSmooth L P A (fun _ => 1) measurable_const

end ArithCoh.Archimedean
