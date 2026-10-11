module

public import RequestProject.Archimedean.ComplexFibreBorelChartExtension
public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition
public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault

/-!
# Actual area integration of compact Borel L1 chart extensions

The original finite sum of weighted inverse-chart pushforwards is integrated
using its actual L1 and Borel data. The resulting finite partition sum collapses
by actual coordinate Jacobians. This includes an original smooth scalar test
multiplier and does not use a continuous-test theorem at a singular pole.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance borelChartIntegralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance borelChartIntegralPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance borelChartIntegralPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

/-- Actual area integration for Borel L1 functions, by the defining pushforward
measures. No continuity hypothesis is used. -/
theorem complexFibreGlobalAreaMeasure_integral_borel
    (F : ComplexRationalPoint C σ → ℂ) (hFm : Measurable F)
    (hF : Integrable F (complexFibreGlobalAreaMeasure C σ hSmooth L P A)) :
    (∫ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∑ i : P.frames, ∫ z : ℂ,
        (complexFibreSupportedAreaDensity C σ hSmooth L P A i z : ℂ) *
          F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  classical
  have hpush (i : P.frames) :
      Integrable F (Measure.map (complexFibreLineFrameChart C σ hSmooth L i.val).symm
        (complexFibreChartAreaMeasure C σ hSmooth L P A i)) := by
    have hall := hF
    rw [complexFibreGlobalAreaMeasure, integrable_finset_sum_measure] at hall
    exact hall i (Finset.mem_univ i)
  rw [complexFibreGlobalAreaMeasure, integral_finset_sum_measure (fun i _ => hpush i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)
    hFm.aestronglyMeasurable]
  rw [complexFibreChartAreaMeasure, integral_withDensity_eq_integral_toReal_smul
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal
    (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i _), Complex.real_smul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz,
    Complex.ofReal_zero, zero_mul]

/-- The actual global area integral of an original compact Borel L1 chart
extension is the unpartitioned integral in its receiving chart. -/
theorem complexFibreBorelChartExtension_integral
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    (hgm : Measurable g) (hg : Integrable g volume) (S : Set ℂ) (hS : IsCompact S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hgzero : ∀ z, z ∉ S → g z = 0) :
    (∫ p, complexFibreBorelChartExtension C σ hSmooth L j g p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∫ z : ℂ, (A.weight j z : ℂ) * g z := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let F := complexFibreBorelChartExtension C σ hSmooth L j g
  let ρ : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ := fun i =>
    (φ i).target.indicator (fun z => (A.weight i z : ℂ) * F ((φ i).symm z))
  have hentry (i : P.frames) (z : ℂ) :
      (complexFibreSupportedAreaDensity C σ hSmooth L P A i z : ℂ) * F ((φ i.val).symm z) =
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z := by
    by_cases hz : z ∈ (φ i.val).target
    · simp only [ρ, Set.indicator_of_mem hz, complexFibreSupportedAreaDensity, Complex.ofReal_mul]
      ring
    · rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz]
      simp only [Complex.ofReal_zero, zero_mul, ρ, Set.indicator_of_notMem hz, mul_zero]
  have hcollapse := complexFibreSupportedDensity_partition_integral C σ hSmooth L P j ρ
    (by intro i z hz; exact Set.indicator_of_notMem hz _)
    (by
      intro i z hz hj
      change z ∈ (φ i).target at hz
      change (φ i).symm z ∉ (φ j).source at hj
      dsimp only [ρ]
      rw [Set.indicator_of_mem hz]
      change (A.weight i z : ℂ) *
        complexFibreBorelChartExtension C σ hSmooth L j g ((φ i).symm z) = 0
      rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth L j g
        (p := (φ i).symm z) hj, mul_zero])
    (by
      intro i z hz
      let T := (φ i).symm.trans (φ j)
      have hi : z ∈ (φ i).target := hz.1
      have hj : T z ∈ (φ j).target := (φ j).map_source hz.2
      have hinv : (φ j).symm (T z) = (φ i).symm z := (φ j).left_inv hz.2
      change ρ i z = (Complex.normSq (deriv T z) : ℂ) * ρ j (T z)
      simp only [ρ, Set.indicator_of_mem hi, Set.indicator_of_mem hj]
      rw [A.transition i j z hz, Complex.ofReal_mul, hinv]
      ring)
    (by
      intro i
      exact (complexFibreBorelChartExtension_supported_integrable C σ hSmooth L P A
        j g hg S hS hSj hgzero i).congr (Eventually.of_forall (hentry i)))
  have hreceiving (z : ℂ) : ρ j z = (A.weight j z : ℂ) * g z := by
    by_cases hz : z ∈ (φ j).target
    · simp only [ρ, Set.indicator_of_mem hz, F]
      rw [complexFibreBorelChartExtension_apply C σ hSmooth L j g ((φ j).map_target hz),
        (φ j).right_inv hz]
    · have hzS : z ∉ S := fun h => hz (hSj h)
      simp only [ρ, Set.indicator_of_notMem hz, hgzero z hzS, mul_zero]
  calc
    _ = ∑ i : P.frames, ∫ z : ℂ,
        (complexFibreSupportedAreaDensity C σ hSmooth L P A i z : ℂ) * F ((φ i.val).symm z) :=
      complexFibreGlobalAreaMeasure_integral_borel C σ hSmooth L P A F
        (complexFibreBorelChartExtension_measurable C σ hSmooth L j g hgm)
        (complexFibreBorelChartExtension_integrable C σ hSmooth L P A j g hgm hg S hS hSj hgzero)
    _ = ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_congr_ae (Eventually.of_forall (hentry i))
    _ = ∫ z : ℂ, ρ j z := hcollapse
    _ = _ := integral_congr_ae (Eventually.of_forall hreceiving)

/-- Multiplication by an original smooth scalar test is a genuine global
integrable pairing and has the literal single-chart area formula. -/
theorem complexFibreBorelChartExtension_smooth_test_pairing
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    (hgm : Measurable g) (hg : Integrable g volume) (S : Set ℂ) (hS : IsCompact S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hgzero : ∀ z, z ∉ S → g z = 0)
    (t : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Integrable (fun p => complexFibreBorelChartExtension C σ hSmooth L j g p * t.val p)
        (complexFibreGlobalAreaMeasure C σ hSmooth L P A) ∧
      (∫ p, complexFibreBorelChartExtension C σ hSmooth L j g p * t.val p
        ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
        ∫ z : ℂ, (A.weight j z : ℂ) * g z *
          t.val ((complexFibreLineFrameChart C σ hSmooth L j).symm z) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L j
  let k : ℂ → ℂ := fun z => g z * t.val (φ.symm z)
  have ht : Continuous t.val := by
    letI := complexFibreChartedSpace C σ hSmooth
    exact t.property.continuous
  let q : ℂ → ComplexRationalPoint C σ := φ.target.piecewise φ.symm (fun _ => j.center)
  have hq : Measurable q :=
    φ.symm.continuousOn.measurable_piecewise continuousOn_const φ.open_target.measurableSet
  have hkzero (z : ℂ) (hz : z ∉ S) : k z = 0 := by
    dsimp only [k]
    rw [hgzero z hz, zero_mul]
  have hkm : Measurable k := by
    have heq : k = fun z => g z * t.val (q z) := by
      funext z
      by_cases hz : z ∈ φ.target
      · simp only [k, q, Set.piecewise_eq_of_mem _ _ _ hz]
      · have hzS : z ∉ S := fun h => hz (hSj h)
        simp only [k, hgzero z hzS, zero_mul]
    rw [heq]
    exact hgm.mul (ht.measurable.comp hq)
  have hki : Integrable k volume :=
    (hg.integrableOn.mul_continuousOn
      (ht.comp_continuousOn (φ.symm.continuousOn.mono hSj)) hS).integrable_of_forall_notMem_eq_zero hkzero
  have hproduct : (fun p => complexFibreBorelChartExtension C σ hSmooth L j g p * t.val p) =
      complexFibreBorelChartExtension C σ hSmooth L j k := by
    funext p
    by_cases hp : p ∈ φ.source
    · rw [complexFibreBorelChartExtension_apply C σ hSmooth L j g hp,
        complexFibreBorelChartExtension_apply C σ hSmooth L j k hp]
      dsimp only [k]
      rw [φ.left_inv hp]
    · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth L j g hp,
        complexFibreBorelChartExtension_eq_zero C σ hSmooth L j k hp, zero_mul]
  simp only [hproduct]
  refine ⟨complexFibreBorelChartExtension_integrable C σ hSmooth L P A
    j k hkm hki S hS hSj hkzero, ?_⟩
  rw [complexFibreBorelChartExtension_integral C σ hSmooth L P A j k hkm hki S hS hSj hkzero]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => (mul_assoc (A.weight j z : ℂ) (g z) (t.val (φ.symm z))).symm)

end ArithCoh.Archimedean
