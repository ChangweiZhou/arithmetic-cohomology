import FaltingsRROriginalNativeSectionNormalization
import FaltingsRROriginalMeetingLogCardReadback
import FaltingsRRActualRestrictionDegree
import FaltingsRRVerticalPrimeSectionCycle
import RequestProject.DRR.Divisor.NormLineTensor
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.Faltings.Calculus.OriginalFiniteFieldActualAffineLineSections
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! The SAME restricted positive-prime canonical
section has finite cokernel, and its logarithmic cardinality is the literal
I04 finite intersection sum. The cokernel is the restricted LINE on the
meeting, not canonically its structure sheaf. Its cardinality is compared
with the full meeting ring by the existing Artinian invertible-module proof.
No coefficient field, reduced support, arbitrary section or degree is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace NumberField
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.ClosedImmersion
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct nonZeroDivisors
local macro "horizontalSectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalSectionOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "horizontalSectionMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  abelianSheaf_hasExt Z


/-- The existing NormMultiplicative integral-coefficient argument, applied to
this particular invertible ideal rather than a newly chosen representative. -/
private theorem originalInvertibleIdeal_finiteQuotient
    {K : Type} [Field K] [NumberField K]
    (B : Type) [CommRing B] [Algebra (𝓞 K) B] [Module.Finite (𝓞 K) B]
    (J : Ideal B) [Module.Invertible B J] : Finite (B ⧸ J) := by
  letI : IsNoetherianRing B := isNoetherianRing_of_finite (𝓞 K) B
  obtain ⟨x, hxJ, hx⟩ := Ideal.nonempty_inter_nonZeroDivisors_of_faithfulSMul (I := J)
  obtain ⟨p, hpmonic, hp⟩ := Algebra.IsIntegral.isIntegral (R := 𝓞 K) x
  obtain ⟨n, hn, hmem⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_non_zero_divisor_root_mem
    (f := algebraMap (𝓞 K) B) (I := J)
    (fun {y} hy => (mem_nonZeroDivisors_iff.mp hx).2 y hy) hxJ hpmonic.ne_zero hp
  let T := B ⧸ J
  let I := Module.annihilator (𝓞 K) T
  have hr : p.coeff n ∈ I := by
    rw [Module.mem_annihilator]
    intro z
    rw [Algebra.smul_def]
    change Ideal.Quotient.mk J (algebraMap (𝓞 K) B (p.coeff n)) * z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hmem), zero_mul]
  have hI : I ≠ ⊥ := by
    intro h
    exact hn (by simpa only [h, Ideal.mem_bot] using hr)
  letI : Finite ((𝓞 K) ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let hT := Module.isTorsionBySet_annihilator (𝓞 K) T
  letI : Module ((𝓞 K) ⧸ I) T := hT.module
  letI : IsScalarTower (𝓞 K) ((𝓞 K) ⧸ I) T := Module.IsTorsionBySet.isScalarTower hT
  letI : Module.Finite (𝓞 K) T := Module.Finite.trans B T
  letI : Module.Finite ((𝓞 K) ⧸ I) T :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ I) T
  exact Module.finite_of_finite ((𝓞 K) ⧸ I)

private theorem originalAffineLine_H1_zero
    {X : Scheme.{0}} [IsAffine X] [X.IsSeparated]
    (L : X.Modules) (hL : LocallyRankOne L)
    {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤)) :
    Subsingleton (HR φ L 1) := by
  letI : CompactSpace X := inferInstance
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  letI : L.IsQuasicoherent := lineBundle_isQuasicoherent A
  exact affine_Hq_subsingleton_of_isQuasicoherent L (isAffineOpen_top X) 1 (by decide)

set_option maxHeartbeats 1000000 in
/-- The native normalization supplies the exact H0 cokernel, not a quotient
with an arbitrary first arrow. The sole cohomological input is affine H1=0. -/
def originalAffineSectionH0CokernelEquiv
    {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] [IsIntegral X]
    (L : X.Modules) (hL : LocallyRankOne L)
    (U : FiniteAffineCover X) (A : LineBundleAtlas L U)
    (a : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L) (ha : Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤)) ≠ 0)
    {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤)) :
    (HR φ L 0 ⧸ LinearMap.range (cohomologyLinearMap φ a 0)) ≃ₗ[R]
      HR φ (restrictQuot (finiteFrameSectionZeroImmersion L U A (Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤)))) L) 0 := by
  let j := finiteFrameSectionZeroImmersion L U A (Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤)))
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A (Scheme.Modules.Hom.app a ⊤ (1 : Γ(X, ⊤)))
  letI := closedImmersion_unit_epi j L hL
  let S := (insertionSequence j L).map (moduleSheafToAb X)
  have hS : S.ShortExact := abelianKernelSequence_shortExact _
  let e := originalNativeSectionKernelIso L hL U A a ha
  let ρ₁ := baseAction φ (twistDown j L)
  let ρ₂ := baseAction φ L
  let ρ₃ := baseAction φ (restrictQuot j L)
  have hf (r : R) : ρ₁.act r ≫ S.f = S.f ≫ ρ₂.act r :=
    module_baseAct_naturality φ (insertionSequence j L).f r
  have hg (r : R) : ρ₂.act r ≫ S.g = S.g ≫ ρ₃.act r :=
    module_baseAct_naturality φ (insertionSequence j L).g r
  let f := cohomologyLinearMap φ (insertionSequence j L).f 0
  let g := cohomologyLinearMap φ (insertionSequence j L).g 0
  let δ := extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  letI : Subsingleton (HR φ (SheafOfModules.unit X.ringCatSheaf) 1) :=
    originalAffineLine_H1_zero _ (locallyRankOne_unit X) φ
  letI : Subsingleton (HR φ (twistDown j L) 1) := by
    constructor
    intro x y
    have hl : ∀ z : HR φ (twistDown j L) 1,
        cohomologyLinearMap φ e.inv 1 (cohomologyLinearMap φ e.hom 1 z) = z := by
      intro z
      change H'map ((moduleSheafToAb X).map e.inv) 1 ⊤
        (H'map ((moduleSheafToAb X).map e.hom) 1 ⊤ z) = z
      rw [← H'map_comp, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
        H'map_id]
    rw [← hl x, ← hl y, Subsingleton.elim (cohomologyLinearMap φ e.hom 1 x)
      (cohomologyLinearMap φ e.hom 1 y)]
  have hgs : Function.Surjective g := by
    intro z
    have h := range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
    have hz : z ∈ LinearMap.range (H'mapR ρ₂ ρ₃ S.g hg 0 ⊤) := by
      rw [h, LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, hy⟩
  have hfg : LinearMap.range f = LinearMap.ker g :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  have hcomp : cohomologyLinearMap φ a 0 =
      f.comp (cohomologyLinearMap φ e.inv 0) := by
    ext z
    change H'map ((moduleSheafToAb X).map a) 0 ⊤ z =
      H'map ((moduleSheafToAb X).map (insertionSequence j L).f) 0 ⊤
        (H'map ((moduleSheafToAb X).map e.inv) 0 ⊤ z)
    have h := congrArg (fun t => H'map ((moduleSheafToAb X).map t) 0 ⊤ z)
      (originalNativeSectionKernelIso_insertion L hL U A a ha)
    dsimp only at h
    rw [Functor.map_comp, H'map_comp] at h
    exact h.symm
  have hrange : LinearMap.range (cohomologyLinearMap φ a 0) = LinearMap.ker g := by
    have htop : LinearMap.range (cohomologyLinearMap φ e.inv 0) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun z => ⟨cohomologyLinearMap φ e.hom 0 z, ?_⟩
      have h := congrArg (fun t => H'map ((moduleSheafToAb X).map t) 0 ⊤ z) e.hom_inv_id
      dsimp only at h
      rw [Functor.map_comp, H'map_comp, CategoryTheory.Functor.map_id, H'map_id] at h
      exact h
    rw [hcomp, LinearMap.range_comp, htop, Submodule.map_top, hfg]
  exact (Submodule.quotEquivOfEq _ _ hrange).trans (g.quotKerEquivOfSurjective hgs)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p q : (horizontalSectionLines% actualRRPrime) C)
  (hp : (C.f p.1).asIdeal = ⊥)
local instance : IsIntegral ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D := (horizontalSectionLines% actualRRPrimeClosure_isIntegral) C p
local instance : IsClosedImmersion ((horizontalSectionLines% actualRRPrimeImmersion) C q) :=
  (horizontalSectionLines% actualRRPrimeImmersion_isClosedImmersion) C q
local instance : IsAffine ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D := isAffine_of_isAffineHom (((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)
local instance : ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D.IsSeparated := inferInstance

/-- Distinctness of the ORIGINAL height-one primes forces the SAME restricted
canonical section to be nonzero. This retains both singleton unit factors. -/
theorem actualRRHorizontalPrimeCanonicalSection_ne_zero (hpq : p ≠ q) : (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι) ≠ 0 := by
  intro hs
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (localFrames_of_locallyRankOne ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))))
  have hz := actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι U A
  have hbot : (finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)).ker = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun k => ⟨U.U k, U.isAffine k⟩) U.covers
    intro k
    rw [finiteFrameSectionZeroImmersion_ideal]
    simp only [lineSectionCoordinateIdeal, hs, map_zero, Ideal.span_singleton_zero,
      Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  have hc : ((horizontalSectionLines% actualRRPrimeImmersion) C q).ker.comap ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι = ⊥ := hz.symm.trans hbot
  obtain ⟨x, hx⟩ : ∃ x : ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι x = p.1 := by
    change p.1 ∈ Set.range ((horizontalSectionLines% actualRRPrimeImmersion) C p)
    rw [(horizontalSectionLines% actualRRPrimeImmersion_range) C p]
    exact subset_closure (Set.mem_singleton p.1)
  have hsupp : x ∈ (((horizontalSectionLines% actualRRPrimeImmersion) C q).ker.comap ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).support := by
    rw [hc, Scheme.IdealSheafData.support_bot]
    trivial
  rw [Scheme.IdealSheafData.support_comap] at hsupp
  change ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι x ∈ (((horizontalSectionLines% actualRRPrimeImmersion) C q).ker.support : Set C.X) at hsupp
  rw [Scheme.Hom.support_ker,
    (horizontalSectionLines% actualRRPrimeImmersion_range) C q, closure_closure, hx] at hsupp
  exact actualRRDistinctPrime_not_specializes C p q hpq
    (specializes_iff_mem_closure.mpr hsupp)

/-- The zero scheme is the full original p×q meeting OVER the original p.
No reduced replacement is made. -/
def actualRRHorizontalPrimeSectionZeroMeetingIso
    (U : FiniteAffineCover ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D) (A : LineBundleAtlas ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U) :
    finiteFrameSectionZeroScheme ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι) ≅ ((horizontalSectionMeeting% actualRRPrimeMeeting) C p q) := by
  let j := finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  have h : (pullback.fst ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRPrimeImmersion) C q)).ker = j.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion ((horizontalSectionLines% actualRRPrimeImmersion) C q) ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).trans
      (actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι U A).symm
  letI := IsClosedImmersion.isIso_lift (pullback.fst ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRPrimeImmersion) C q)) j h
  exact asIso (IsClosedImmersion.lift (pullback.fst ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRPrimeImmersion) C q)) j h.le)

theorem actualRRHorizontalPrimeSectionZeroMeetingIso_over
    (U : FiniteAffineCover ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D) (A : LineBundleAtlas ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U) :
    (actualRRHorizontalPrimeSectionZeroMeetingIso C hregular hdim p q hp U A).hom ≫ (pullback.fst ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRPrimeImmersion) C q)) =
      finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι) :=
  IsClosedImmersion.lift_fac _ _ _

include hregular hdim hp in
/-- Finiteness is derived from the actual invertible section ideal in the
finite-flat horizontal coordinate algebra. It is NOT assumed in logcard. -/
theorem actualRRHorizontalPrimeMeeting_sectionsFinite (hpq : p ≠ q) : Finite Γ(((horizontalSectionMeeting% actualRRPrimeMeeting) C p q), ⊤) := by
  letI : Algebra (𝓞 K) Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) := (baseHom (((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)).toAlgebra
  letI : Module.Finite (𝓞 K) Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) := curve_sections_finite C ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp) (fun _ => rfl)
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (localFrames_of_locallyRankOne ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))))
  let j := finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  let Z := finiteFrameSectionZeroScheme ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  letI : IsAffine Z := isAffine_of_isAffineHom j
  let J := RingHom.ker j.appTop.hom
  have hs := actualRRHorizontalPrimeCanonicalSection_ne_zero C hregular hdim p q hp hpq
  have hI := nativeZeroIdeal_locallyRankOne ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) hs
  letI : Module.Invertible Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) Γ(immersionIdealSheaf j, ⊤) :=
    originalAffine_lineSheafSections_invertible _ hI
  let eJ : Γ(immersionIdealSheaf j, ⊤) ≃ₗ[Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤)] J :=
    (immersionIdealSectionsIso j ⊤).toLinearEquiv
  letI : Module.Invertible Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) J := Module.Invertible.congr eJ
  letI : Finite (Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) ⧸ J) := originalInvertibleIdeal_finiteQuotient (K := K) Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) J
  let eR : (Γ(((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D, ⊤) ⧸ J) ≃+* Γ(Z, ⊤) :=
    RingHom.quotientKerEquivOfSurjective (j.app_surjective ⊤ (isAffineOpen_top ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).D))
  letI : Finite Γ(Z, ⊤) := Finite.of_equiv _ eR.toEquiv
  let e := actualRRHorizontalPrimeSectionZeroMeetingIso C hregular hdim p q hp U A
  exact Finite.of_equiv Γ(Z, ⊤) (asIso e.inv.appTop).commRingCatIsoToRingEquiv.toEquiv

/-- The full meeting's arbitrary restricted LINE has the same cardinal as
its full ring. This is precisely the existing finite-Artinian Pic-triviality
proof behind NormMultiplicative, not a claimed canonical trivialization. -/
private def originalFiniteAffineLineSectionsEquivRing
    {Z : Scheme.{0}} [IsAffine Z] [Z.IsSeparated] [Finite Γ(Z, ⊤)]
    (M : Z.Modules) (hM : LocallyRankOne M) : Γ(M, ⊤) ≃ₗ[Γ(Z, ⊤)] Γ(Z, ⊤) := by
  letI : IsArtinianRing Γ(Z, ⊤) := isArtinian_of_finite
  letI : Module.Invertible Γ(Z, ⊤) Γ(M, ⊤) :=
    originalAffine_lineSheafSections_invertible M hM
  exact Classical.choice (Module.Invertible.free_iff_linearEquiv.mp inferInstance)

instance actualRRHorizontalRestrictionSectionCokernel_addCommGroup :
    AddCommGroup ((horizontalSectionOriginal% actualRRHorizontalRestrictionSectionCokernel)
      C hregular hdim p q hp) :=
  inferInstanceAs (AddCommGroup
    ((HR (baseHom (((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)) ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) 0) ⧸
      LinearMap.range ((horizontalSectionOriginal% actualRRHorizontalRestrictionSectionH0)
        C hregular hdim p q hp)))

set_option maxHeartbeats 1000000 in
/-- Actual H0 cokernel of the original canonical section, including its
finite scheme nilpotents, compared with the full original meeting ring. -/
def actualRRHorizontalPrimeSectionCokernelEquivMeeting (hpq : p ≠ q) :
    (horizontalSectionOriginal% actualRRHorizontalRestrictionSectionCokernel)
      C hregular hdim p q hp ≃+ Γ(((horizontalSectionMeeting% actualRRPrimeMeeting) C p q), ⊤) := by
  let hAtlas := exists_finiteAffineAtlas ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (localFrames_of_locallyRankOne ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))))
  let U := hAtlas.choose
  let A := hAtlas.choose_spec.some
  let j := finiteFrameSectionZeroImmersion ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  let Z := finiteFrameSectionZeroScheme ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A (actualRRPrimeSingletonPullbackSection C hregular hdim q ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι)
  letI : IsAffine Z := isAffine_of_isAffineHom j
  let e := actualRRHorizontalPrimeSectionZeroMeetingIso C hregular hdim p q hp U A
  let eR : Γ(Z, ⊤) ≃+* Γ(((horizontalSectionMeeting% actualRRPrimeMeeting) C p q), ⊤) := (asIso e.inv.appTop).commRingCatIsoToRingEquiv
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  letI : Finite Γ(Z, ⊤) := Finite.of_equiv Γ(((horizontalSectionMeeting% actualRRPrimeMeeting) C p q), ⊤) eR.symm.toEquiv
  let M := (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)))
  have hM : LocallyRankOne M := pullback_locallyRankOne j ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)))
  let hs := actualRRHorizontalPrimeCanonicalSection_ne_zero C hregular hdim p q hp hpq
  let eQ := originalAffineSectionH0CokernelEquiv ((Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).obj ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) (pullback_locallyRankOne ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)) ((horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q))) U A ((pullbackUnitIso ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).inv ≫ (Scheme.Modules.pullback ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι).map ((horizontalSectionOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q)) hs (baseHom (((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f))
  let eH := closedImmersion_sheafH_overBase_linearEquiv j M 0 (((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)
  exact eQ.toAddEquiv.trans (eH.toAddEquiv.trans
    ((H0Sec (baseHom (j ≫ ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ≫ C.f)) M).trans
      ((originalFiniteAffineLineSectionsEquivRing M hM).toAddEquiv.trans eR.toAddEquiv)))

/-- Finite local intersection readback for the actual section cokernel.
The sum on the right is the literal original I04 surface quotient-length sum. -/
theorem actualRRHorizontalPrimeSectionCokernel_log_card (hpq : p ≠ q) :
    Real.log (Nat.card ((horizontalSectionOriginal% actualRRHorizontalRestrictionSectionCokernel)
      C hregular hdim p q hp) : ℝ) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  letI : IsAffine ((horizontalSectionMeeting% actualRRPrimeMeeting) C p q) := isAffine_of_isAffineHom (pullback.fst ((horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp).ι ((horizontalSectionLines% actualRRPrimeImmersion) C q))
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  rw [Nat.card_congr (actualRRHorizontalPrimeSectionCokernelEquivMeeting
    C hregular hdim p q hp hpq).toEquiv]
  exact actualRRPrimeMeeting_log_card_eq_finiteIntersection C p q hdim hpq

end ArithCoh.Faltings.RiemannRochConstruction
