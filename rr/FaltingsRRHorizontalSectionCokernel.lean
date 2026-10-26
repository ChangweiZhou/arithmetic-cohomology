import FaltingsRROriginalNativeSectionNormalization
import FaltingsRROriginalMeetingLogCardReadback
import FaltingsRRVerticalPrimeSectionCycle
import RequestProject.DRR.Divisor.NormLineTensor
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.Faltings.Calculus.OriginalFiniteFieldActualAffineLineSections
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! SOURCE ONLY / UNCOMPILED. The SAME restricted positive-prime canonical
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
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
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
    intro z
    change (algebraMap (𝓞 K) T (p.coeff n)) * z = 0
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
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

/-- The native normalization supplies the exact H0 cokernel, not a quotient
with an arbitrary first arrow. The sole cohomological input is affine H1=0. -/
def originalAffineSectionH0CokernelEquiv
    {X : Scheme.{0}} [IsAffine X] [X.IsSeparated] [IsIntegral X]
    (L : X.Modules) (hL : LocallyRankOne L)
    (U : FiniteAffineCover X) (A : LineBundleAtlas L U)
    (a : SheafOfModules.unit X.ringCatSheaf ⟶ L) (ha : a.app ⊤ 1 ≠ 0)
    {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤)) :
    (HR φ L 0 ⧸ LinearMap.range (cohomologyLinearMap φ a 0)) ≃ₗ[R]
      HR φ (restrictQuot (finiteFrameSectionZeroImmersion L U A (a.app ⊤ 1)) L) 0 := by
  let j := finiteFrameSectionZeroImmersion L U A (a.app ⊤ 1)
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A (a.app ⊤ 1)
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
  letI : Subsingleton (HR φ (twistDown j L) 1) :=
    (cohomologyEquiv φ e 1).toEquiv.subsingleton
  have hgs : Function.Surjective g := by
    intro z
    have h := range_H'mapR_g_eq_ker_extConnR hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
    have hz : z ∈ LinearMap.range g := by
      rw [h]
      exact Subsingleton.elim _ _
    exact hz
  have hfg : LinearMap.range f = LinearMap.ker g :=
    range_H'mapR_f_eq_ker_H'mapR_g hS ρ₁ ρ₂ ρ₃ hf hg 0 ⊤
  have hcomp : cohomologyLinearMap φ a 0 =
      f.comp (cohomologyEquiv φ e.symm 0).toLinearMap := by
    ext z
    change H'map ((moduleSheafToAb X).map a) 0 ⊤ z =
      H'map ((moduleSheafToAb X).map (insertionSequence j L).f) 0 ⊤
        (H'map ((moduleSheafToAb X).map e.inv) 0 ⊤ z)
    rw [← H'map_comp, ← Functor.map_comp, originalNativeSectionKernelIso_insertion]
  have hrange : LinearMap.range (cohomologyLinearMap φ a 0) = LinearMap.ker g := by
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hfg]
  exact (Submodule.quotEquivOfEq _ _ hrange).trans (g.quotKerEquivOfSurjective hgs)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p q : (horizontalSectionLines% actualRRPrime) C)
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (horizontalSectionLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "N" => (horizontalSectionLines% actualRRDivisorSheaf) C hregular hdim
  (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "hN" => (horizontalSectionLines% actualRRDivisorSheaf_locallyRankOne)
  C hregular hdim (finitePrime ((horizontalSectionLines% actualRRPrime) C) (InfinitePlace K) q)
local notation "L" => (Scheme.Modules.pullback E.ι).obj N
local notation "hL" => pullback_locallyRankOne E.ι N hN
local notation "a" => (pullbackUnitIso E.ι).inv ≫ (Scheme.Modules.pullback E.ι).map
  ((horizontalSectionOriginal% actualRRPrimeSingletonCanonicalSection) C hregular hdim q)
local notation "s" => actualRRPrimeSingletonPullbackSection C hregular hdim q E.ι
local notation "Zpq" => (horizontalSectionMeeting% actualRRPrimeMeeting) C p q
local notation "iq" => (horizontalSectionLines% actualRRPrimeImmersion) C q
local notation "jPQ" => pullback.fst E.ι iq
local instance : IsIntegral E.D := (horizontalSectionLines% actualRRPrimeClosure_isIntegral) C p
local instance : IsClosedImmersion iq :=
  (horizontalSectionLines% actualRRPrimeImmersion_isClosedImmersion) C q
local instance : IsAffine E.D := isAffine_of_isAffineHom (E.ι ≫ C.f)
local instance : E.D.IsSeparated := inferInstance
local instance : IsAffine Zpq := isAffine_of_isAffineHom jPQ

/-- Distinctness of the ORIGINAL height-one primes forces the SAME restricted
canonical section to be nonzero. This retains both singleton unit factors. -/
theorem actualRRHorizontalPrimeCanonicalSection_ne_zero (hpq : p ≠ q) : s ≠ 0 := by
  intro hs
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  have hz := actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q E.ι U A
  have hbot : (finiteFrameSectionZeroImmersion L U A s).ker = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun k => ⟨U.U k, U.isAffine k⟩) U.covers
    intro k
    rw [finiteFrameSectionZeroImmersion_ideal]
    simp only [lineSectionCoordinateIdeal, hs, map_zero, Ideal.span_singleton_zero,
      Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  have hc : iq.ker.comap E.ι = ⊥ := hz.symm.trans hbot
  obtain ⟨x, hx⟩ : ∃ x : E.D, E.ι x = p.1 := by
    change p.1 ∈ Set.range E.ι
    rw [(horizontalSectionLines% actualRRPrimeImmersion_range) C p]
    exact subset_closure (Set.mem_singleton p.1)
  have hsupp : x ∈ (iq.ker.comap E.ι).support := by
    rw [hc, Scheme.IdealSheafData.support_bot]
    trivial
  rw [Scheme.IdealSheafData.support_comap] at hsupp
  change E.ι x ∈ iq.ker.support at hsupp
  rw [Scheme.Hom.support_ker,
    (horizontalSectionLines% actualRRPrimeImmersion_range) C q, closure_closure, hx] at hsupp
  exact actualRRDistinctPrime_not_specializes C p q hpq
    (specializes_iff_mem_closure.mpr hsupp)

/-- The zero scheme is the full original p×q meeting OVER the original p.
No reduced replacement is made. -/
def actualRRHorizontalPrimeSectionZeroMeetingIso
    (U : FiniteAffineCover E.D) (A : LineBundleAtlas L U) :
    finiteFrameSectionZeroScheme L U A s ≅ Zpq := by
  let j := finiteFrameSectionZeroImmersion L U A s
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A s
  have h : jPQ.ker = j.ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion iq E.ι).trans
      (actualRRPrimeSingletonPullback_zeroIdeal C hregular hdim q E.ι U A).symm
  letI := IsClosedImmersion.isIso_lift jPQ j h
  exact asIso (IsClosedImmersion.lift jPQ j h.le)

theorem actualRRHorizontalPrimeSectionZeroMeetingIso_over
    (U : FiniteAffineCover E.D) (A : LineBundleAtlas L U) :
    (actualRRHorizontalPrimeSectionZeroMeetingIso C hregular hdim p q hp U A).hom ≫ jPQ =
      finiteFrameSectionZeroImmersion L U A s :=
  IsClosedImmersion.lift_fac _ _ _

/-- Finiteness is derived from the actual invertible section ideal in the
finite-flat horizontal coordinate algebra. It is NOT assumed in logcard. -/
theorem actualRRHorizontalPrimeMeeting_sectionsFinite (hpq : p ≠ q) : Finite Γ(Zpq, ⊤) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
  letI : Module.Finite (𝓞 K) Γ(E.D, ⊤) := curve_sections_finite C E (fun _ => rfl)
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  let j := finiteFrameSectionZeroImmersion L U A s
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A s
  let Z := finiteFrameSectionZeroScheme L U A s
  letI : IsAffine Z := isAffine_of_isAffineHom j
  let J := RingHom.ker j.appTop.hom
  have hs := actualRRHorizontalPrimeCanonicalSection_ne_zero C hregular hdim p q hp hpq
  have hI := nativeZeroIdeal_locallyRankOne L U A s hL hs
  letI : Module.Invertible Γ(E.D, ⊤) Γ(immersionIdealSheaf j, ⊤) :=
    originalAffine_lineSheafSections_invertible _ hI
  let eJ : Γ(immersionIdealSheaf j, ⊤) ≃ₗ[Γ(E.D, ⊤)] J :=
    (immersionIdealSectionsIso j ⊤).toLinearEquiv
  letI : Module.Invertible Γ(E.D, ⊤) J := Module.Invertible.congr eJ
  letI : Finite (Γ(E.D, ⊤) ⧸ J) := originalInvertibleIdeal_finiteQuotient Γ(E.D, ⊤) J
  let eR : (Γ(E.D, ⊤) ⧸ J) ≃+* Γ(Z, ⊤) :=
    RingHom.quotientKerEquivOfSurjective (j.app_surjective ⊤ (isAffineOpen_top E.D))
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

/-- Actual H0 cokernel of the original canonical section, including its
finite scheme nilpotents, compared with the full original meeting ring. -/
def actualRRHorizontalPrimeSectionCokernelEquivMeeting (hpq : p ≠ q) :
    (horizontalSectionOriginal% actualRRHorizontalRestrictionSectionCokernel)
      C hregular hdim p q hp ≃+ Γ(Zpq, ⊤) := by
  obtain ⟨U, ⟨A⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  let j := finiteFrameSectionZeroImmersion L U A s
  let Z := finiteFrameSectionZeroScheme L U A s
  letI : IsClosedImmersion j := finiteFrameSectionZeroImmersion_isClosed L U A s
  letI : IsAffine Z := isAffine_of_isAffineHom j
  let e := actualRRHorizontalPrimeSectionZeroMeetingIso C hregular hdim p q hp U A
  let eR : Γ(Z, ⊤) ≃+* Γ(Zpq, ⊤) := (asIso e.inv.appTop).commRingCatIsoToRingEquiv
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  letI : Finite Γ(Z, ⊤) := Finite.of_equiv Γ(Zpq, ⊤) eR.symm.toEquiv
  let M := (Scheme.Modules.pullback j).obj L
  have hM : LocallyRankOne M := pullback_locallyRankOne j L hL
  let hs := actualRRHorizontalPrimeCanonicalSection_ne_zero C hregular hdim p q hp hpq
  let eQ := originalAffineSectionH0CokernelEquiv L hL U A a hs (baseHom (E.ι ≫ C.f))
  let eH := closedImmersion_sheafH_overBase_linearEquiv j M 0 (E.ι ≫ C.f)
  exact eQ.toAddEquiv.trans (eH.toAddEquiv.trans
    ((H0Sec (baseHom (j ≫ E.ι ≫ C.f)) M).trans
      ((originalFiniteAffineLineSectionsEquivRing M hM).toAddEquiv.trans eR.toAddEquiv)))

/-- Finite local intersection readback for the actual section cokernel.
The sum on the right is the literal original I04 surface quotient-length sum. -/
theorem actualRRHorizontalPrimeSectionCokernel_log_card (hpq : p ≠ q) :
    Real.log (Nat.card ((horizontalSectionOriginal% actualRRHorizontalRestrictionSectionCokernel)
      C hregular hdim p q hp) : ℝ) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  letI := actualRRHorizontalPrimeMeeting_sectionsFinite C hregular hdim p q hp hpq
  rw [Nat.card_congr (actualRRHorizontalPrimeSectionCokernelEquivMeeting
    C hregular hdim p q hp hpq).toEquiv]
  exact actualRRPrimeMeeting_log_card_eq_finiteIntersection C p q hdim hpq

end ArithCoh.Faltings.RiemannRochConstruction
