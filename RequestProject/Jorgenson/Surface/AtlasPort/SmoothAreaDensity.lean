module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrameCoordinateDerivatives
public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothLineMetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Constructed smooth positive area density in the actual curve charts

The density is the finite partition sum of squared coordinate-transition
derivatives. The genuine derivative cocycle gives its exact Jacobian law;
actual inverse transitions give positivity. Combined with the constructed
line metric it gives the scalar and dbar coefficient density transformation
laws needed for global integration. No integral change-of-variables theorem
or completed global Hodge operator is asserted by this module.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreFrameTransition_normSq_deriv_smooth
    (i j : 𝔛.ι) :
    ContDiffOn ℝ ∞
      (fun z => Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z))
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source := by
  have hAn := (complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).deriv
  have h := (hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hre := Complex.reCLM.contDiff.comp_contDiffOn h
  have him := Complex.imCLM.contDiff.comp_contDiffOn h
  simpa only [Complex.normSq_apply] using (hre.mul hre).add (him.mul him)

theorem complexFibreAreaDensity_summand_smooth
    (i j : 𝔛.ι)
    (ρ : 𝔐 → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight 𝔛 ρ)
    (hs : tsupport ρ ⊆ (complexFibreLineFrameChart 𝔛 j).source) :
    ContDiffOn ℝ ∞ (fun z =>
      ρ ((complexFibreLineFrameChart 𝔛 i).symm z) *
        Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z))
      (complexFibreLineFrameChart 𝔛 i).target := by
  let φ := complexFibreLineFrameChart 𝔛
  intro z hz
  by_cases hp : (φ i).symm z ∈ tsupport ρ
  · have hz' : z ∈ ((φ i).symm.trans (φ j)).source := ⟨hz, hs hp⟩
    have hder := complexFibreFrameTransition_normSq_deriv_smooth 𝔛 i j
    exact (((hρ i).contDiffAt ((φ i).open_target.mem_nhds hz)).mul
      (hder.contDiffAt (((φ i).symm.trans (φ j)).open_source.mem_nhds hz'))).contDiffWithinAt
  · have hzero : ρ =ᶠ[𝓝 ((φ i).symm z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
    have hpull : (fun y => ρ ((φ i).symm y)) =ᶠ[𝓝 z] 0 :=
      hzero.comp_tendsto ((φ i).continuousAt_symm hz)
    have hlocal : ContDiffAt ℝ ∞ (fun y =>
        ρ ((φ i).symm y) * Complex.normSq (deriv ((φ i).symm.trans (φ j)) y)) z := by
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact hpull.mono (fun y hy => by
        change ρ ((φ i).symm y) = 0 at hy
        simp only [hy, zero_mul])
    exact hlocal.contDiffWithinAt

def complexFibreAreaDensityWeight
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) (z : ℂ) : ℝ :=
  ∑ k : P.frames,
    P.weight k ((complexFibreLineFrameChart 𝔛 i).symm z) *
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 k.val)) z)

theorem complexFibreAreaDensityWeight_smooth
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreAreaDensityWeight 𝔛 P i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  apply ContDiffOn.sum
  intro k _
  exact complexFibreAreaDensity_summand_smooth 𝔛 i k.val
    (P.weight k) (P.smooth k) (P.support k)

theorem complexFibreAreaDensityWeight_pos
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    0 < complexFibreAreaDensityWeight 𝔛 P i z := by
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
    exact mul_nonneg (P.nonneg j p) (Complex.normSq_nonneg _)
  · refine ⟨k, Finset.mem_univ _, mul_pos hk ?_⟩
    exact Complex.normSq_pos.mpr
      (complexFibreFrameTransition_deriv_ne_zero 𝔛 i k.val ⟨hz, hpk⟩)

/-- The area density transforms by the actual squared Jacobian factor. -/
theorem complexFibreAreaDensityWeight_transition
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreAreaDensityWeight 𝔛 P i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
      complexFibreAreaDensityWeight 𝔛 P j
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ i).symm z
  have hpoint : (φ j).symm (((φ i).symm.trans (φ j)) z) = p := (φ j).left_inv hz.2
  change (∑ k : P.frames, P.weight k p * Complex.normSq (deriv ((φ i).symm.trans (φ k.val)) z)) =
    Complex.normSq (deriv ((φ i).symm.trans (φ j)) z) *
      ∑ k : P.frames, P.weight k ((φ j).symm (((φ i).symm.trans (φ j)) z)) *
        Complex.normSq (deriv ((φ j).symm.trans (φ k.val)) (((φ i).symm.trans (φ j)) z))
  rw [hpoint, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : P.weight k p = 0
  · simp only [hk, zero_mul, mul_zero]
  · have hpk : p ∈ (φ k.val).source :=
      P.support k (subset_tsupport _ (Function.mem_support.mpr hk))
    rw [complexFibreFrameTransition_deriv_cocycle 𝔛 i j k.val hz ⟨hz.1, hpk⟩,
      Complex.normSq_mul]
    ring

structure ComplexFibreSmoothAreaDensity where
  weight : 𝔛.ι → ℂ → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (weight i)
    (complexFibreLineFrameChart 𝔛 i).target
  positive : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target → 0 < weight i z
  transition : ∀ i j z,
    z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
    weight i z =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
      weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z)

def complexFibreSmoothAreaDensityOfPartition
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    ComplexFibreSmoothAreaDensity 𝔛 where
  weight := complexFibreAreaDensityWeight 𝔛 P
  smooth := complexFibreAreaDensityWeight_smooth 𝔛 P
  positive := fun i z hz => complexFibreAreaDensityWeight_pos 𝔛 P i hz
  transition := fun i j z hz => complexFibreAreaDensityWeight_transition 𝔛 P i j hz

/-- Original coefficient descent, the actual Hermitian metric, and constructed
area density give the scalar energy density's precise Jacobian law. -/
theorem complexFibreLineArea_density_invariant
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (a : ℂ) :
    A.weight i z * (H.weight i z * Complex.normSq
      (complexFibreLineFrameCoefficient 𝔛 i j z * a)) =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
      (A.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        (H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) * Complex.normSq a)) := by
  rw [complexFibreLineMetric_normSq_invariant 𝔛 H i j z hz a,
    A.transition i j z hz]
  ring

/-- The dbar coefficient density has the same Jacobian law, using the
actual conjugate derivative in the existing form descent convention. -/
theorem complexFibreLineDbar_density_invariant
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (a : ℂ) :
    H.weight i z * Complex.normSq
      (complexFibreLineFrameCoefficient 𝔛 i j z *
        (a * star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z))) =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        (H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) * Complex.normSq a) := by
  rw [complexFibreLineMetric_normSq_invariant 𝔛 H i j z hz,
    Complex.normSq_mul]
  simp only [Complex.star_def, Complex.normSq_conj]
  ring

end ArithCoh.Archimedean.AtlasPort