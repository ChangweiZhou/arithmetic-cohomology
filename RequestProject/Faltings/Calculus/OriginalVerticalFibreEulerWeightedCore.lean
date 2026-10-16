module

public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSixTermEuler
public import RequestProject.Faltings.Calculus.FibreResidueCohomologyFiniteCore
public import RequestProject.Faltings.Calculus.OriginalMeetingGlobalWeightedSumCore
public import RequestProject.Faltings.Calculus.FiniteSchemeH0DegreeCore
public import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.InsertionKernel
public import RequestProject.TwistGeneration.KernelLinearSequencesCore
public import RequestProject.PNCohomology.LESFinitenessCore
public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore

/-! Actual horizontal insertion on the full scheme-theoretic vertical fibre.
The finite zero scheme is literally E_v, with its existing map to X_v. The
Euler increment of the actual restriction kernel equals the sum over all
meeting points of original local lengths times surface residue degrees.
Both H1 terms remain. No identification with an individual component, Cartier
line identification of the kernel, or higher-cohomology vanishing is assumed.
The ENat sum is finite by the checked global coordinate-dimension formula;
its toNat therefore preserves the entire weighted intersection number. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 5000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.ClosedImmersion ArithCoh.ProjectiveFiniteness
open ArithCoh.TwistGeneration ArithCoh.DRR.Divisor

local instance (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual finite supported quotient has the independent coordinate-algebra H0. -/
private def finiteClosedQuotientH0EquivCoordinate
    {k : Type} [Field k] [Finite k] {X Z : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : Z ⟶ X)
    [IsClosedImmersion a] [IsFinite (a ≫ p)]
    (L : X.Modules) (hL : LocallyRankOne L) :
    letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
    HR (baseHom p) (restrictQuot a L) 0 ≃ₗ[k] Γ(Z, ⊤) := by
  let N := (Scheme.Modules.pullback a).obj L
  have hN : LocallyRankOne N := pullback_locallyRankOne a L hL
  letI : Algebra k Γ(Z, ⊤) := (baseHom (a ≫ p)).toAlgebra
  exact (closedImmersion_sheafH_overBase_linearEquiv a N 0 p).trans
    (finiteScheme_lineH0EquivRing (k := k) (a ≫ p) N hN)

/-- Only the quotient H1 vanishes: its actual finite support is affine. -/
private theorem finiteClosedQuotientH1_subsingleton
    {k : Type} [Field k] {X Z : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : Z ⟶ X)
    [IsClosedImmersion a] [IsFinite (a ≫ p)]
    (L : X.Modules) (hL : LocallyRankOne L) :
    Subsingleton (HR (baseHom p) (restrictQuot a L) 1) := by
  let N := (Scheme.Modules.pullback a).obj L
  letI : IsAffine Z := isAffine_of_isAffineHom (a ≫ p)
  letI : CompactSpace Z := inferInstance
  have hN : LocallyRankOne N := pullback_locallyRankOne a L hL
  letI : N.IsQuasicoherent := by
    have hLocal (z : Z) :
        ∃ U : Z.Opens, z ∈ U ∧ Nonempty (ModuleTrivialOn N U) := by
      obtain ⟨U, hz, ⟨e⟩⟩ := hN z
      exact ⟨U, hz, ⟨lineCoordinatesOfRestrictionIso e⟩⟩
    obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas N hLocal
    exact lineBundle_isQuasicoherent A
  letI : Subsingleton (HR (baseHom (a ≫ p)) N 1) :=
    affine_Hq_subsingleton_of_isQuasicoherent N (isAffineOpen_top Z) 1 (by decide)
  exact (closedImmersion_sheafH_overBase_linearEquiv a N 1 p).toEquiv.subsingleton

/-- The canonical kernel row supplies finiteness and its own Euler identity. -/
private theorem canonicalKernel_finite_euler
    {k : Type} [Field k] {X : Scheme.{0}}
    (φ : k →+* Γ(X, ⊤)) (L Q : X.Modules) (f : L ⟶ Q) [Epi f]
    [Module.Finite k (HR φ L 0)] [Module.Finite k (HR φ L 1)]
    [Module.Finite k (HR φ Q 0)] [Subsingleton (HR φ Q 1)] :
    (Module.finrank k (HR φ L 0) : ℤ) -
        (Module.finrank k (HR φ L 1) : ℤ) =
      ((Module.finrank k (HR φ (kernel f) 0) : ℤ) -
        (Module.finrank k (HR φ (kernel f) 1) : ℤ)) +
      (Module.finrank k (HR φ Q 0) : ℤ) := by
  have hS := abelianKernelSequence_shortExact f
  let ρB := baseAction φ (kernel f)
  let ρL := baseAction φ L
  let ρQ := baseAction φ Q
  have hf (r : k) :
      ρB.act r ≫ (abelianKernelSequence f).f =
        (abelianKernelSequence f).f ≫ ρL.act r :=
    module_baseAct_naturality φ (kernel.ι f) r
  have hg (r : k) :
      ρL.act r ≫ (abelianKernelSequence f).g =
        (abelianKernelSequence f).g ≫ ρQ.act r :=
    module_baseAct_naturality φ f r
  let f0 : HR φ (kernel f) 0 →ₗ[k] HR φ L 0 :=
    H'mapR ρB ρL (abelianKernelSequence f).f hf 0 ⊤
  let g0 : HR φ L 0 →ₗ[k] HR φ Q 0 :=
    H'mapR ρL ρQ (abelianKernelSequence f).g hg 0 ⊤
  let δ0 : HR φ Q 0 →ₗ[k] HR φ (kernel f) 1 :=
    extConnR hS ρB ρL ρQ hf hg 0 ⊤
  let f1 : HR φ (kernel f) 1 →ₗ[k] HR φ L 1 :=
    H'mapR ρB ρL (abelianKernelSequence f).f hf 1 ⊤
  let g1 : HR φ L 1 →ₗ[k] HR φ Q 1 :=
    H'mapR ρL ρQ (abelianKernelSequence f).g hg 1 ⊤
  have hinj : Function.Injective f0 :=
    ArithCoh.DRR.H'mapR_f_zero_injective hS ρB ρL hf ⊤
  have hfg : LinearMap.range f0 = LinearMap.ker g0 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρB ρL ρQ hf hg 0 ⊤
  have hgδ : LinearMap.range g0 = LinearMap.ker δ0 :=
    range_H'mapR_g_eq_ker_extConnR hS ρB ρL ρQ hf hg 0 ⊤
  have hδf : LinearMap.range δ0 = LinearMap.ker f1 :=
    ArithCoh.DRR.range_extConnR_eq_ker_H'mapR_f hS ρB ρL ρQ hf hg ⊤ 0
  have hfg1 : LinearMap.range f1 = LinearMap.ker g1 :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρB ρL ρQ hf hg 1 ⊤
  letI : Module.Finite k (HR φ Q 1) := inferInstance
  letI : Module.Finite k (HR φ (kernel f) 0) := FiniteDimensional.of_injective f0 hinj
  letI : Module.Finite k (HR φ (kernel f) 1) := module_finite_of_exact δ0 f1 hδf
  have hsurj : Function.Surjective g1 := fun y => ⟨0, Subsingleton.elim _ _⟩
  have hEuler := originalFiniteField_sixTerm_eulerRank (k := k)
    f0 g0 δ0 f1 g1 hinj hfg hgδ hδf hfg1 hsurj
  have hQ1rank : Module.finrank k (HR φ Q 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hQ1rank, Nat.cast_zero, sub_zero] at hEuler
  exact hEuler

/-- The existing meeting map has exactly the original finite-fibre structure map. -/
private theorem fullFibreMeeting_overBase
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    originalHorizontalVerticalMeetingToVerticalFibre C E (originalFiniteBasePrime v) ≫
        C.f.fiberToSpecResidueField (originalFiniteBasePrime v) =
      (originalHorizontalCartierToBase C E).fiberToSpecResidueField
        (originalFiniteBasePrime v) := by
  unfold originalHorizontalVerticalMeetingToVerticalFibre
  simp [Scheme.Hom.fiberToSpecResidueField, originalHorizontalCartierToBase]

/-- Closedness is derived for the existing map, without replacing its carrier. -/
private theorem fullFibreMeeting_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      (originalHorizontalVerticalMeetingToVerticalFibre C E (originalFiniteBasePrime v)) := by
  let vp := originalFiniteBasePrime v
  let a := originalHorizontalVerticalMeetingToVerticalFibre C E vp
  let j := C.f.fiberι vp
  letI : IsClosedImmersion j := originalVerticalFibre_isClosedImmersion C v
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp) :=
    originalFiniteBasePrime_isClosedImmersion v
  letI : IsClosedImmersion ((originalHorizontalCartierToBase C E).fiberι vp) := by
    change IsClosedImmersion (pullback.fst (originalHorizontalCartierToBase C E)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp))
    infer_instance
  have hcomp : a ≫ j = originalHorizontalVerticalMeetingImmersion C E vp := by
    dsimp [a, j]
    unfold originalHorizontalVerticalMeetingToVerticalFibre
    simp [Scheme.Hom.fiberι, originalHorizontalVerticalMeetingImmersion]
  letI : IsClosedImmersion (a ≫ j) := by
    rw [hcomp]
    dsimp [originalHorizontalVerticalMeetingImmersion]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion a j

/-- On the full vertical fibre, genuine horizontal restriction changes the
actual H0-minus-H1 Euler number by the complete nonreduced local weighted sum.
The line input is only local rank one; properness constructs its finite atlas. -/
theorem originalVerticalFibre_horizontalInsertion_euler_eq_weightedIntersection
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L : (C.f.fiber (originalFiniteBasePrime v)).Modules)
    (hL : LocallyRankOne L) :
    let vp := originalFiniteBasePrime v
    let k := kappaV v
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let a := originalHorizontalVerticalMeetingToVerticalFibre C E vp
    let p := C.f.fiberToSpecResidueField vp
    letI : Finite W := by
      letI : IsFinite (originalHorizontalCartierToBase C E) :=
        originalHorizontalCartierToBase_isFinite C E
      letI : IsAffine W := inferInstance
      letI : Finite Γ(W, ⊤) := originalHorizontalVerticalMeeting_sections_finite C E v
      letI : IsArtinianRing Γ(W, ⊤) := isArtinian_of_finite
      letI : Finite (Spec Γ(W, ⊤)) :=
        inferInstanceAs (Finite (PrimeSpectrum Γ(W, ⊤)))
      exact Finite.of_equiv (Spec Γ(W, ⊤)) W.isoSpec.hom.homeomorph.toEquiv.symm
    letI : Fintype W := Fintype.ofFinite W
    ((Module.finrank k (HR (baseHom p) L 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) L 1) : ℤ)) -
      ((Module.finrank k (HR (baseHom p) (twistDown a L) 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) (twistDown a L) 1) : ℤ)) =
      ((∑ z : W,
        let x := originalHorizontalVerticalMeetingImmersion C E vp z
        letI := originalSurfaceResidueFieldAlgebra C x
        originalHorizontalVertical_localIntersectionLength C E vp z *
          (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
            (C.X.residueField x) : ℕ∞)).toNat : ℤ) := by
  let vp := originalFiniteBasePrime v
  let k := kappaV v
  let Xv := C.f.fiber vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let a : W ⟶ Xv := originalHorizontalVerticalMeetingToVerticalFibre C E vp
  let p := C.f.fiberToSpecResidueField vp
  let π := (originalHorizontalCartierToBase C E).fiberToSpecResidueField vp
  let φ : k →+* Γ(Xv, ⊤) := baseHom p
  have hap : a ≫ p = π := fullFibreMeeting_overBase C E v
  letI : IsClosedImmersion a := fullFibreMeeting_isClosedImmersion C E v
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsFinite π := by
    change IsFinite (pullback.snd (originalHorizontalCartierToBase C E)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp))
    infer_instance
  letI : IsFinite (a ≫ p) := by rw [hap]; infer_instance
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Algebra k Γ(W, ⊤) := (baseHom π).toAlgebra
  letI : Module.Finite k Γ(W, ⊤) := finiteScheme_sections_moduleFinite (k := k) π
  letI : IsAffine W := isAffine_of_isAffineHom π
  letI : Finite Γ(W, ⊤) := originalHorizontalVerticalMeeting_sections_finite C E v
  letI : IsArtinianRing Γ(W, ⊤) := isArtinian_of_finite
  letI : Finite (Spec Γ(W, ⊤)) :=
    inferInstanceAs (Finite (PrimeSpectrum Γ(W, ⊤)))
  letI : Finite W :=
    Finite.of_equiv (Spec Γ(W, ⊤)) W.isoSpec.hom.homeomorph.toEquiv.symm
  letI : Fintype W := Fintype.ofFinite W
  letI : IsProper C.f := C.proper
  letI : IsProper p := by
    change IsProper (pullback.snd C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp))
    infer_instance
  letI : CompactSpace Xv := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL)
  let Q := restrictQuot a L
  let f : L ⟶ Q := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app L
  letI : Epi f := closedImmersion_unit_epi a L hL
  let e0 : HR φ Q 0 ≃ₗ[k] Γ(W, ⊤) := by
    let T (q : W ⟶ Spec (CommRingCat.of k)) :=
      letI : Algebra k Γ(W, ⊤) := (baseHom q).toAlgebra
      HR φ Q 0 ≃ₗ[k] Γ(W, ⊤)
    exact (congrArg T hap).mp
      (finiteClosedQuotientH0EquivCoordinate (k := k) p a L hL)
  letI : Module.Finite k (HR φ Q 0) := Module.Finite.equiv e0.symm
  letI : Subsingleton (HR φ Q 1) :=
    finiteClosedQuotientH1_subsingleton (k := k) p a L hL
  letI : Module.Finite k (HR φ L 0) :=
    verticalFibre_cohomology_finite_over_residueField C v L A 0
  letI : Module.Finite k (HR φ L 1) :=
    verticalFibre_cohomology_finite_over_residueField C v L A 1
  have hEuler := canonicalKernel_finite_euler φ L Q f
  have hdegree : Module.finrank k (HR φ Q 0) = Module.finrank k Γ(W, ⊤) :=
    e0.finrank_eq
  rw [hdegree] at hEuler
  have hcoordinate :
      ((Module.finrank k (HR φ L 0) : ℤ) -
          (Module.finrank k (HR φ L 1) : ℤ)) -
        ((Module.finrank k (HR φ (twistDown a L) 0) : ℤ) -
          (Module.finrank k (HR φ (twistDown a L) 1) : ℤ)) =
        (Module.finrank k Γ(W, ⊤) : ℤ) := by
    change ((Module.finrank k (HR φ L 0) : ℤ) -
        (Module.finrank k (HR φ L 1) : ℤ)) -
      ((Module.finrank k (HR φ (kernel f) 0) : ℤ) -
        (Module.finrank k (HR φ (kernel f) 1) : ℤ)) =
      (Module.finrank k Γ(W, ⊤) : ℤ)
    omega
  let weight (z : W) : ℕ∞ :=
    let x := originalHorizontalVerticalMeetingImmersion C E vp z
    letI := originalSurfaceResidueFieldAlgebra C x
    originalHorizontalVertical_localIntersectionLength C E vp z *
      (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x) : ℕ∞)
  have hweighted : (Module.finrank k Γ(W, ⊤) : ℕ∞) = ∑ z : W, weight z :=
    originalHorizontalVerticalMeeting_sections_finrank_eq_sum_localLength_mul_surfaceResidue_finrank
      C E v
  have hdegreeNat : Module.finrank k Γ(W, ⊤) = (∑ z : W, weight z).toNat := by
    simpa only [ENat.toNat_coe] using congrArg ENat.toNat hweighted
  change ((Module.finrank k (HR φ L 0) : ℤ) -
      (Module.finrank k (HR φ L 1) : ℤ)) -
    ((Module.finrank k (HR φ (twistDown a L) 0) : ℤ) -
      (Module.finrank k (HR φ (twistDown a L) 1) : ℤ)) =
    ((∑ z : W, weight z).toNat : ℤ)
  exact hcoordinate.trans (congrArg (fun n : ℕ => (n : ℤ)) hdegreeNat)

end ArithCoh.Faltings.Calculus
