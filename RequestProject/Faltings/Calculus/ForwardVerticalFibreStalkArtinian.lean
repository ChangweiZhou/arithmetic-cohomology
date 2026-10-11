import RequestProject.Faltings.Calculus.ForwardVerticalStalkQuotientComparison
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.RingTheory.Artinian.Ring

/-!
# Faltings §2: finish genuine H×V quotient comparison UP TO base-change kernel

Let C/X/O_K be the original arithmetic curve, E an ACTUAL DRR
finite-flat horizontal Cartier divisor, and v a NONZERO finite base
prime. The genuine meeting W := E_v is a scheme finite over kappa(v).

Mathlib already proves a finite morphism has locally Artinian
scheme-theoretic fibres. Here we also prove each actual stalk
O_{W,z} is an Artinian ring, by localizing Artinian affine
sections at z (Mathlib's existing scheme localization and
Artinian localization theorems). This is NOT an abstract
Artinian-ring assumption on the desired arithmetic quotient.

The original surface quotient is already related by a proved
ring equivalence to the horizontal-stalk quotient:
    O_{X,x}/(I_E+I_v)
      ≅ O_{E,e}/(I_v · O_{E,e}).

The second equivalence is now constructed from the REAL closed
fibre immersion W→E, CONDITIONED only on the precise
base-change KERNEL identity

    ker(O_{E,e}→O_{W,z}) = (I_v · O_{E,e}).

That identity is a purely geometric/stalk base-change predecessor,
not a numerical pairing, length, RR or Artinian hypothesis.
It is the remaining exact gluing obligation: derive it from
Mathlib IdealSheafData.comap + ker_fst_of_isClosedImmersion and
the canonical pullback square W ≅ E ×_X X_v.

Conditional on this single kernel identity, the actual
surface-stalk quotient has a ring equivalence to O_{W,z},
which is proved Artinian; finite arithmetic Cartier module
length then FOLLOWS, rather than being assumed.

No surface regularity, Green metric or Riemann--Roch result
is silently claimed. All theorems are WIP Lean source and
must pass pinned compiler/kernel verification.
-/

set_option autoImplicit false
noncomputable section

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

/-- The TRUE vertical fibre embedding W→E is a closed immersion
over a nonzero finite prime. This is a base-change conclusion,
not a structure field in a new geometric model. -/
theorem originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      ((originalHorizontalCartierToBase C E).fiberι
        (originalFiniteBasePrime v)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
    originalFiniteBasePrime_isClosedImmersion v
  change IsClosedImmersion
    (pullback.fst (E.ι ≫ C.f)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)))
  infer_instance

/-- Precise BASE CHANGE KERNEL equation still missing geometrically.
It is a named actual-stalk condition, NOT a value of the final
intersection pairing or its length. The source/target are the
original horizontal stalk O_E and meeting fibre stalk O_W.

The required field should eventually be discharged from
`Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`
and the canonical scheme-fibre pullback comparison. -/
def originalHorizontalVertical_kernelBaseChangeCondition
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)) : Prop :=
  let vp := originalFiniteBasePrime v
  let ez : E.D := (E.ι ≫ C.f).fiberι vp z
  let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
    (E.ι.stalkMap ez).hom
  let j := (E.ι ≫ C.f).fiberι vp
  RingHom.ker (j.stalkMap z).hom =
    (originalHorizontalVertical_localVerticalIdeal C E vp z).map f

/-- True horizontal-stalk quotient by the vertical ideal is
canonically the ACTUAL meeting-scheme stalk under the single
base-change kernel identity. The proof uses only the first
isomorphism theorem on the original closed fibre immersion. -/
noncomputable def originalHorizontalVertical_horizontalQuotientEquivFibreStalk
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    let vp := originalFiniteBasePrime v
    let ez : E.D := (E.ι ≫ C.f).fiberι vp z
    let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
      (E.ι.stalkMap ez).hom
    (E.D.presheaf.stalk ez ⧸
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f)
      ≃+*
    ((originalHorizontalVerticalMeetingScheme C E vp).presheaf.stalk z) := by
  dsimp only
  let vp := originalFiniteBasePrime v
  let j := (E.ι ≫ C.f).fiberι vp
  letI : IsClosedImmersion j :=
    originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion C E v
  let f : C.X.presheaf.stalk (E.ι (j z)) →+*
      E.D.presheaf.stalk (j z) :=
    (E.ι.stalkMap (j z)).hom
  have hj : Function.Surjective (j.stalkMap z).hom :=
    j.stalkMap_surjective z
  change
    (E.D.presheaf.stalk (j z) ⧸
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f)
      ≃+*
    ((originalHorizontalVerticalMeetingScheme C E vp).presheaf.stalk z)
  have hKer : RingHom.ker (j.stalkMap z).hom =
      (originalHorizontalVertical_localVerticalIdeal C E vp z).map f :=
    hKernel
  exact (Ideal.quotEquivOfEq hKer.symm).trans
    (RingHom.quotientKerEquivOfSurjective hj)

/-- The ACTUAL surface quotient A/(I_E+I_v) is now identified
with the actual scheme-theoretic fibre stalk O_{W,z}. This is
the precise algebraic target of the previous forward iteration.
The sole remaining input is the geometric base-change KERNEL
comparison, not a finite-length or Artinianity assumption. -/
noncomputable def originalHorizontalVertical_surfaceQuotientEquivFibreStalk
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E
          (originalFiniteBasePrime v) z ⊔
        originalHorizontalVertical_localVerticalIdeal C E
          (originalFiniteBasePrime v) z)) ≃+*
    ((originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)).presheaf.stalk z) := by
  exact
    (originalHorizontalVertical_surfaceQuotientEquivHorizontalQuotient
      C E (originalFiniteBasePrime v) z).trans
    (originalHorizontalVertical_horizontalQuotientEquivFibreStalk
      C E v z hKernel)

/-- Actual H×V arithmetic local module length is finite
CONDITIONAL ONLY on the unresolved geometric kernel/base-change
identity. Artinianity of the meeting fibre's original stalk is
PROVED from DRR finiteness and Mathlib, not assumed as hArtinian.
This is the needed conditional forward endpoint toward the
full §2 horizontal/vertical local number. -/
theorem originalHorizontalVertical_localLength_finite_of_fibreKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    originalHorizontalVertical_localIntersectionLength C E
      (originalFiniteBasePrime v) z ≠ ⊤ := by
  let vp := originalFiniteBasePrime v
  let ez : E.D := (E.ι ≫ C.f).fiberι vp z
  let f : C.X.presheaf.stalk (E.ι ez) →+* E.D.presheaf.stalk ez :=
    (E.ι.stalkMap ez).hom
  have hRight : IsArtinianRing
      (E.D.presheaf.stalk ez ⧸
        (originalHorizontalVertical_localVerticalIdeal C E vp z).map f) := by
    let e := originalHorizontalVertical_horizontalQuotientEquivFibreStalk
      C E v z hKernel
    letI : IsArtinianRing
        ((originalHorizontalVerticalMeetingScheme C E vp).presheaf.stalk z) :=
      originalHorizontalVerticalMeeting_stalk_isArtinian C E v z
    exact e.symm.surjective.isArtinianRing
  exact originalHorizontalVertical_localLength_finite_of_horizontalQuotient
    C E vp z hRight

end ArithCoh.Faltings.Calculus
