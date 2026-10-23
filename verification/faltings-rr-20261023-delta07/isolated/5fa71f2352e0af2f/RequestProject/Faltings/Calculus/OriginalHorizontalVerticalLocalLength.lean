module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalSurfaceQuotient
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Length

/-! The original finite local intersection length, attached to the actual
meeting-fibre stalk. No surface Noetherianity or length value is assumed. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

/-- Actual locally Artinian scheme stalks are Artinian rings.
Proof: an affine neighborhood of a point has Artinian coordinate
ring, and its stalk is that ring localized at a prime.
This is constructed from Mathlib geometry, not a supplied
stalk-Artinian hypothesis. -/
theorem originalLocallyArtinianScheme_stalk_isArtinian
    (W : Scheme) [IsLocallyArtinian W] (z : W) :
    IsArtinianRing (W.presheaf.stalk z) := by
  obtain ⟨U, hU, hz, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) (by simp)
  letI : Algebra Γ(W, U) (W.presheaf.stalk z) :=
    W.presheaf.algebra_section_stalk ⟨z, hz⟩
  letI : IsLocalization.AtPrime (W.presheaf.stalk z)
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hU.isLocalization_stalk ⟨z, hz⟩
  letI : IsArtinianRing Γ(W, U) :=
    IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U, hU⟩
  exact IsArtinianRing.localization_artinian
    (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
    (W.presheaf.stalk z)

variable {K : Type} [Field K] [NumberField K]

/-- The honest local intersection MODULE LENGTH. We preserve the
possibility `⊤`, rather than disguising it via ENat.toNat.
The quotient is formed from TWO actual immersion-stalk kernels. -/
noncomputable def originalHorizontalVertical_localIntersectionLength
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) : ℕ∞ :=
  Module.length
    (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z))
    (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
        originalHorizontalVertical_localVerticalIdeal C E v z))

/-- For a TRUE finite-flat horizontal Cartier divisor, the
ACTUAL finite-place scheme fibre W=(E→S).fiber(v) has ARTINIAN
local rings at all of its points. In particular no hArtinian
field may be passed by a caller. -/
theorem originalHorizontalVerticalMeeting_stalk_isArtinian
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)) :
    IsArtinianRing
      ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).presheaf.stalk z) := by
  let e := originalHorizontalCartierToBase C E
  letI : IsFinite e :=
    originalHorizontalCartierToBase_isFinite C E
  letI : LocallyQuasiFinite e := inferInstance
  letI : IsLocallyArtinian (e.fiber (originalFiniteBasePrime v)) :=
    inferInstance
  exact originalLocallyArtinianScheme_stalk_isArtinian
    (e.fiber (originalFiniteBasePrime v)) z

/-- Finite length of the original surface quotient over its original
surface stalk. The actual meeting-fibre equivalence supplies Artinianity;
the cyclic quotient supplies finite generation for Hopkins–Levitzki. -/
theorem originalHorizontalVertical_localLength_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    originalHorizontalVertical_localIntersectionLength C E
      (originalFiniteBasePrime v) z ≠ ⊤ := by
  let A := C.X.presheaf.stalk
    (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z)
  let I : Ideal A :=
    originalHorizontalVertical_localHorizontalIdeal C E (originalFiniteBasePrime v) z ⊔
      originalHorizontalVertical_localVerticalIdeal C E (originalFiniteBasePrime v) z
  let e : (A ⧸ I) ≃+*
      (originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)).presheaf.stalk z :=
    originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual C E v z
  letI : IsArtinianRing
      ((originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)).presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_isArtinian C E v z
  letI : IsArtinianRing (A ⧸ I) := e.symm.surjective.isArtinianRing
  have hSurj : Function.Surjective (algebraMap A (A ⧸ I)) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩
  letI : IsArtinian A (A ⧸ I) := isArtinian_of_surjective_algebraMap hSurj
  letI : IsNoetherian A (A ⧸ I) := isNoetherian_of_finite_isArtinian (A ⧸ I)
  change Module.length A (A ⧸ I) ≠ ⊤
  exact Module.length_ne_top

end ArithCoh.Faltings.Calculus

