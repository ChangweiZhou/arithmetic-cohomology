module

public import RequestProject.Archimedean.ComplexFibreFiniteFramePartition

/-!
# A smooth positive Hermitian metric on actual line descent coefficients

For the genuine evaluated transition convention `f_i = g_ij f_j`, set
`h_i = Σ_k ρ_k / normSq(g_ik)`. Here the partition is constructed on a finite
cover by actual frames. Supported extension handles each boundary; actual
nonvanishing and cocycles prove positivity and the inverse metric law.

This is a metric on the existing coefficient atlas. No intrinsic point-fibre
module, integrated L2 norm, Hodge theorem, or Quillen metric is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance smoothLineMetricPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The reciprocal squared norm of an actual transition is real smooth on its
complete overlap. Nonvanishing is proved from the actual inverse transition. -/
theorem complexFibreLineFrameCoefficient_inv_normSq_smooth
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞
      (fun z => (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i j z))⁻¹)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source := by
  have hAn := complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j
  have hg := (hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hg
  have him := Complex.imCLM.contDiff.comp_contDiffOn hg
  have hn : ContDiffOn ℝ ∞
      (fun z => Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i j z))
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source := by
    simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  exact hn.inv (fun z hz => (Complex.normSq_pos.mpr
    (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i j z hz)).ne')

/-- Subordinate support makes the literal weighted reciprocal smooth through
the boundary where the actual frame coefficient was defined to be zero. -/
theorem complexFibreLineMetric_summand_smooth
    (i j : ComplexFibreLineFrameChartIndex C σ L)
    (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ)
    (hs : tsupport ρ ⊆ (complexFibreLineFrameChart C σ hSmooth L j).source) :
    ContDiffOn ℝ ∞ (fun z =>
      ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z) *
        (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i j z))⁻¹)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  intro z hz
  by_cases hp : (φ i).symm z ∈ tsupport ρ
  · have hz' : z ∈ ((φ i).symm.trans (φ j)).source := ⟨hz, hs hp⟩
    have hF := complexFibreLineFrameCoefficient_inv_normSq_smooth C σ hSmooth L i j
    exact (((hρ i).contDiffAt ((φ i).open_target.mem_nhds hz)).mul
      (hF.contDiffAt (((φ i).symm.trans (φ j)).open_source.mem_nhds hz'))).contDiffWithinAt
  · have hzero : ρ =ᶠ[𝓝 ((φ i).symm z)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hp
    have hpull : (fun y => ρ ((φ i).symm y)) =ᶠ[𝓝 z] 0 :=
      hzero.comp_tendsto ((φ i).continuousAt_symm hz)
    have hlocal : ContDiffAt ℝ ∞ (fun y =>
        ρ ((φ i).symm y) *
          (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i j y))⁻¹) z := by
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact hpull.mono (fun y hy => by
        change ρ ((φ i).symm y) = 0 at hy
        simp only [hy, zero_mul])
    exact hlocal.contDiffWithinAt

/-- Explicit partition sum defining the metric weight in every actual chart. -/
def complexFibreLineMetricWeight
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ :=
  ∑ k : P.frames, P.weight k ((complexFibreLineFrameChart C σ hSmooth L i).symm z) *
    (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i k.val z))⁻¹

/-- The constructed chart metric weights are real C-infinity. -/
theorem complexFibreLineMetricWeight_smooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreLineMetricWeight C σ hSmooth L P i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  apply ContDiffOn.sum
  intro k _
  exact complexFibreLineMetric_summand_smooth C σ hSmooth L i k.val
    (P.weight k) (P.smooth k) (P.support k)

/-- At every actual target coordinate at least one strictly positive partition
weight multiplies a strictly positive genuine reciprocal squared transition. -/
theorem complexFibreLineMetricWeight_pos
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    0 < complexFibreLineMetricWeight C σ hSmooth L P i z := by
  classical
  let p := (complexFibreLineFrameChart C σ hSmooth L i).symm z
  have hpos : ∃ k : P.frames, 0 < P.weight k p := by
    by_contra! h
    have hzero : ∀ k, P.weight k p = 0 := fun k => le_antisymm (h k) (P.nonneg k p)
    have hone := P.sum_one p
    simp only [hzero, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  obtain ⟨k, hk⟩ := hpos
  have hpk : p ∈ (complexFibreLineFrameChart C σ hSmooth L k.val).source :=
    P.support k (subset_tsupport _ (Function.mem_support.mpr hk.ne'))
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (P.nonneg j p) (inv_nonneg.mpr (Complex.normSq_nonneg _))
  · refine ⟨k, Finset.mem_univ _, mul_pos hk (inv_pos.mpr ?_)⟩
    exact Complex.normSq_pos.mpr
      (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i k.val z ⟨hz, hpk⟩)

/-- Exact inverse transition law for the constructed weights, obtained from
the actual evaluated three-frame identity wherever a partition term is nonzero. -/
theorem complexFibreLineMetricWeight_transition
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineMetricWeight C σ hSmooth L P i z =
      Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L j i
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
      complexFibreLineMetricWeight C σ hSmooth L P j
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  let p := (φ i).symm z
  have hi : p ∈ (φ i).source := (φ i).map_target hz.1
  have hj : p ∈ (φ j).source := hz.2
  have hzi : (φ i) p = z := (φ i).right_inv hz.1
  have hpj : (φ j).symm ((φ j) p) = p := (φ j).left_inv hj
  change (∑ k : P.frames, P.weight k p * (Complex.normSq (g i k.val z))⁻¹) =
    Complex.normSq (g j i ((φ j) p)) *
      ∑ k : P.frames, P.weight k ((φ j).symm ((φ j) p)) *
        (Complex.normSq (g j k.val ((φ j) p)))⁻¹
  rw [hpj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : P.weight k p = 0
  · simp only [hk, zero_mul, mul_zero]
  · have hpk : p ∈ (φ k.val).source :=
      P.support k (subset_tsupport _ (Function.mem_support.mpr hk))
    have hik := complexFibreLineFrameCoefficient_apply C σ hSmooth L i k.val p hi hpk
    have hji := complexFibreLineFrameCoefficient_apply C σ hSmooth L j i p hj hi
    have hjk := complexFibreLineFrameCoefficient_apply C σ hSmooth L j k.val p hj hpk
    rw [hzi] at hik
    change g i k.val z = _ at hik
    change g j i ((φ j) p) = _ at hji
    change g j k.val ((φ j) p) = _ at hjk
    rw [hik, hji, hjk]
    have hc := complexLineTransitionAt_comp C σ j.frame i.frame k.val.frame p
      hj.2 hi.2 hpk.2
    have hn : Complex.normSq (complexLineTransitionAt C σ j.frame i.frame p hj.2 hi.2) ≠ 0 :=
      (Complex.normSq_pos.mpr
        (complexLineTransitionAt_ne_zero C σ j.frame i.frame p hj.2 hi.2)).ne'
    rw [← hc, Complex.normSq_mul, mul_inv_rev]
    calc
      _ = P.weight k p *
          ((Complex.normSq (complexLineTransitionAt C σ i.frame k.val.frame p hi.2 hpk.2))⁻¹ *
            (Complex.normSq (complexLineTransitionAt C σ j.frame i.frame p hj.2 hi.2) *
              (Complex.normSq (complexLineTransitionAt C σ j.frame i.frame p hj.2 hi.2))⁻¹)) := by
        rw [mul_inv_cancel₀ hn, mul_one]
      _ = _ := by ring

/-- A smooth positive Hermitian metric on the actual descent coefficient
atlas, without any assumed metric or unconstructed intrinsic fibre. -/
structure ComplexFibreSmoothLineCoefficientMetric where
  weight : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (weight i)
    (complexFibreLineFrameChart C σ hSmooth L i).target
  positive : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
    0 < weight i z
  transition : ∀ i j z,
    z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source →
    weight i z =
      Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L j i
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
      weight j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z)

/-- Construct the coefficient metric from a genuine finite partition. -/
def complexFibreSmoothLineCoefficientMetricOfPartition
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L where
  weight := complexFibreLineMetricWeight C σ hSmooth L P
  smooth := complexFibreLineMetricWeight_smooth C σ hSmooth L P
  positive := complexFibreLineMetricWeight_pos C σ hSmooth L P
  transition := complexFibreLineMetricWeight_transition C σ hSmooth L P

/-- A smooth positive coefficient metric exists with no supplied partition,
weights, gluing, positivity, Gram matrix, or metric assumptions. -/
def complexFibreSmoothLineCoefficientMetric (hL : LocallyRankOne L) :
    ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L :=
  complexFibreSmoothLineCoefficientMetricOfPartition C σ hSmooth L
    (complexFibreFiniteFramePartition C σ hSmooth L hL)

/-- Squared lengths are invariant under the original coefficient descent law. -/
theorem complexFibreLineMetric_normSq_invariant
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (a : ℂ) :
    H.weight i z * Complex.normSq
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z * a) =
      H.weight j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) * Complex.normSq a := by
  have hr := congrArg Complex.normSq
    (complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth L i j z hz)
  rw [Complex.normSq_mul, map_one] at hr
  rw [H.transition i j z hz, Complex.normSq_mul]
  calc
    _ = (Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L i j z) *
        Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L j i
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z))) *
        (H.weight j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) * Complex.normSq a) := by ring
    _ = _ := by rw [hr, one_mul]

/-- Nonzero local coefficients have strictly positive constructed length. -/
theorem complexFibreLineMetric_normSq_pos
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (a : ℂ) (ha : a ≠ 0) : 0 < H.weight i z * Complex.normSq a :=
  mul_pos (H.positive i z hz) (Complex.normSq_pos.mpr ha)

end ArithCoh.Archimedean
