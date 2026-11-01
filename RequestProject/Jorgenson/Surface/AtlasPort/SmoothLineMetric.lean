module

public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteFramePartition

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

open CategoryTheory TopologicalSpace Filter

open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The reciprocal squared norm of an actual transition is real smooth on its
complete overlap. Nonvanishing is proved from the actual inverse transition. -/
theorem complexFibreLineFrameCoefficient_inv_normSq_smooth
    (i j : 𝔛.ι) :
    ContDiffOn ℝ ∞
      (fun z => (Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z))⁻¹)
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source := by
  have hAn := complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i j
  have hg := (hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hg
  have him := Complex.imCLM.contDiff.comp_contDiffOn hg
  have hn : ContDiffOn ℝ ∞
      (fun z => Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z))
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source := by
    simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)
  exact hn.inv (fun z hz => (Complex.normSq_pos.mpr
    (complexFibreLineFrameCoefficient_ne_zero 𝔛 i j z hz)).ne')

/-- Subordinate support makes the literal weighted reciprocal smooth through
the boundary where the actual frame coefficient was defined to be zero. -/
theorem complexFibreLineMetric_summand_smooth
    (i j : 𝔛.ι)
    (ρ : 𝔐 → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight 𝔛 ρ)
    (hs : tsupport ρ ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    ContDiffOn ℝ ∞ (fun z =>
      ρ ((complexFibreLineFrameChart 𝔛 i).symm z) *
        (Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z))⁻¹)
      (complexFibreLineFrameChart 𝔛 i).target := by
  let φ := complexFibreLineFrameChart 𝔛
  intro z hz
  by_cases hp : (φ i).symm z ∈ tsupport ρ
  · have hz' : z ∈ ((φ i).symm.trans (φ j)).source := ⟨hz, hs hp⟩
    have hF := complexFibreLineFrameCoefficient_inv_normSq_smooth 𝔛 i j
    exact (((hρ i).contDiffAt ((φ i).open_target.mem_nhds hz)).mul
      (hF.contDiffAt (((φ i).symm.trans (φ j)).open_source.mem_nhds hz'))).contDiffWithinAt
  · have hzero : ρ =ᶠ[𝓝 ((φ i).symm z)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hp
    have hpull : (fun y => ρ ((φ i).symm y)) =ᶠ[𝓝 z] 0 :=
      hzero.comp_tendsto ((φ i).continuousAt_symm hz)
    have hlocal : ContDiffAt ℝ ∞ (fun y =>
        ρ ((φ i).symm y) *
          (Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j y))⁻¹) z := by
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact hpull.mono (fun y hy => by
        change ρ ((φ i).symm y) = 0 at hy
        simp only [hy, zero_mul])
    exact hlocal.contDiffWithinAt

/-- Explicit partition sum defining the metric weight in every actual chart. -/
def complexFibreLineMetricWeight
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) (z : ℂ) : ℝ :=
  ∑ k : P.frames, P.weight k ((complexFibreLineFrameChart 𝔛 i).symm z) *
    (Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i k.val z))⁻¹

/-- The constructed chart metric weights are real C-infinity. -/
theorem complexFibreLineMetricWeight_smooth
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreLineMetricWeight 𝔛 P i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  apply ContDiffOn.sum
  intro k _
  exact complexFibreLineMetric_summand_smooth 𝔛 i k.val
    (P.weight k) (P.smooth k) (P.support k)

/-- At every actual target coordinate at least one strictly positive partition
weight multiplies a strictly positive genuine reciprocal squared transition. -/
theorem complexFibreLineMetricWeight_pos
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    0 < complexFibreLineMetricWeight 𝔛 P i z := by
  classical
  let p := (complexFibreLineFrameChart 𝔛 i).symm z
  have hpos : ∃ k : P.frames, 0 < P.weight k p := by
    by_contra! h
    have hzero : ∀ k, P.weight k p = 0 := fun k => le_antisymm (h k) (P.nonneg k p)
    have hone := P.sum_one p
    simp only [hzero, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  obtain ⟨k, hk⟩ := hpos
  have hpk : p ∈ (complexFibreLineFrameChart 𝔛 k.val).source :=
    P.support k (subset_tsupport _ (Function.mem_support.mpr hk.ne'))
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (P.nonneg j p) (inv_nonneg.mpr (Complex.normSq_nonneg _))
  · refine ⟨k, Finset.mem_univ _, mul_pos hk (inv_pos.mpr ?_)⟩
    exact Complex.normSq_pos.mpr
      (complexFibreLineFrameCoefficient_ne_zero 𝔛 i k.val z ⟨hz, hpk⟩)

/-- Exact inverse transition law for the constructed weights, obtained from
the actual evaluated three-frame identity wherever a partition term is nonzero. -/
theorem complexFibreLineMetricWeight_transition
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineMetricWeight 𝔛 P i z =
      Complex.normSq (complexFibreLineFrameCoefficient 𝔛 j i
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z)) *
      complexFibreLineMetricWeight 𝔛 P j
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let g := complexFibreLineFrameCoefficient 𝔛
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
    have hc := complexFibreLineFrameCoefficient_comp_transport 𝔛 i j k.val z hz hpk
    have hr := complexFibreLineFrameCoefficient_mul_reverse_transport 𝔛 i j z hz
    change g i j z * g j k.val ((φ j) p) = g i k.val z at hc
    change g i j z * g j i ((φ j) p) = 1 at hr
    have hr' := congrArg Complex.normSq hr
    rw [Complex.normSq_mul, map_one] at hr'
    rw [← hc, Complex.normSq_mul, mul_inv_rev, eq_inv_of_mul_eq_one_right hr']
    ring

/-- A smooth positive Hermitian metric on the actual descent coefficient
atlas, without any assumed metric or unconstructed intrinsic fibre. -/
structure ComplexFibreSmoothLineCoefficientMetric where
  weight : 𝔛.ι → ℂ → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (weight i)
    (complexFibreLineFrameChart 𝔛 i).target
  positive : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
    0 < weight i z
  transition : ∀ i j z,
    z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
    weight i z =
      Complex.normSq (complexFibreLineFrameCoefficient 𝔛 j i
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z)) *
      weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z)

/-- Construct the coefficient metric from a genuine finite partition. -/
def complexFibreSmoothLineCoefficientMetricOfPartition
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    ComplexFibreSmoothLineCoefficientMetric 𝔛 where
  weight := complexFibreLineMetricWeight 𝔛 P
  smooth := complexFibreLineMetricWeight_smooth 𝔛 P
  positive := complexFibreLineMetricWeight_pos 𝔛 P
  transition := complexFibreLineMetricWeight_transition 𝔛 P

/-- Squared lengths are invariant under the original coefficient descent law. -/
theorem complexFibreLineMetric_normSq_invariant
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (a : ℂ) :
    H.weight i z * Complex.normSq
      (complexFibreLineFrameCoefficient 𝔛 i j z * a) =
      H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) * Complex.normSq a := by
  have hr := congrArg Complex.normSq
    (complexFibreLineFrameCoefficient_mul_reverse_transport 𝔛 i j z hz)
  rw [Complex.normSq_mul, map_one] at hr
  rw [H.transition i j z hz, Complex.normSq_mul]
  calc
    _ = (Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z) *
        Complex.normSq (complexFibreLineFrameCoefficient 𝔛 j i
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z))) *
        (H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) * Complex.normSq a) := by ring
    _ = _ := by rw [hr, one_mul]

/-- Nonzero local coefficients have strictly positive constructed length. -/
theorem complexFibreLineMetric_normSq_pos
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (a : ℂ) (ha : a ≠ 0) : 0 < H.weight i z * Complex.normSq a :=
  mul_pos (H.positive i z hz) (Complex.normSq_pos.mpr ha)

end ArithCoh.Archimedean.AtlasPort