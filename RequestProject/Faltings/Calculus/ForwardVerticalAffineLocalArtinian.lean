import RequestProject.Faltings.Calculus.ForwardVerticalTensorFibreFinite
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.AtPrime

/-!
# Faltings §2: the ACTUAL arithmetic affine vertical quotient has finite local rings

The prior sweep reused DRR to prove the true vertical affine
quotient B/(vB) is Artinian, and this sweep proves it is in fact
a finite SET (from B finite over O_K and O_K/v finite).

This file localizes that concrete quotient at an arbitrary
prime q of its OWN spectrum and derives:

  - the local ring (B/vB)_q is Artinian,
    by Mathlib's EXISTING Artinian localization theorem;
  - the local ring is also a FINITE SET,
    because localization of an Artinian ring is a SURJECTIVE
    image of the original finite ring;
  - the quotient by its actual maximal ideal is finite,
    so the correct residue-field cardinality exists.

No numerical intersection, local length, Green metric,
regularity, or RR theorem is a hypothesis.

This supplies the missing FINITE LOCAL ALGEBRA producer once
the scheme-theoretic horizontal fibre is identified with
Spec(B/vB) using the canonical affine fibre isomorphism;
the remaining comparison from that affine-local ring to
the original surface-stalk quotient is treated separately.

Do NOT count this as a proof of global Weil-to-Cartier or
the diagonal self-intersection. It is a source-level Lean
proof draft until a focused compiler/kernel receipt exists.
-/

set_option autoImplicit false
noncomputable section

open NumberField

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {B : Type*} [CommRing B] [Algebra (𝓞 K) B]
    [Module.Finite (𝓞 K) B]

/-- Actual local quotient of the genuine finite vertical algebra
is Artinian. The global quotient's Artinianity was already proved
by the DRR finite-algebra result; we REUSE Mathlib localization. -/
theorem numberFieldVerticalQuotient_localArtinian
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (q : PrimeSpectrum
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v)) :
    IsArtinianRing
      (Localization.AtPrime q.asIdeal) := by
  letI : IsArtinianRing
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) :=
    numberFieldVerticalExtendedQuotient_isArtinian (B := B) v
  exact IsArtinianRing.localization_artinian
    q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)

/-- Every local ring of the TRUE vertical quotient is a finite set.
Proof: the original quotient is finite and localization of an
Artinian ring is a surjective image, not a free finite-local-ring
hypothesis. -/
theorem numberFieldVerticalQuotient_localFinite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (q : PrimeSpectrum
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v)) :
    Finite (Localization.AtPrime q.asIdeal) := by
  let R := B ⧸ numberFieldVerticalExtendedIdeal (B := B) v
  letI : Finite R :=
    numberFieldVerticalExtendedQuotient_finite (B := B) v
  letI : IsArtinianRing R :=
    numberFieldVerticalExtendedQuotient_isArtinian (B := B) v
  have hSurj :
      Function.Surjective
        (algebraMap R (Localization.AtPrime q.asIdeal)) :=
    IsArtinianRing.localization_surjective
      q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)
  exact Finite.of_surjective
    (algebraMap R (Localization.AtPrime q.asIdeal)) hSurj

/-- The actual local RESIDUE QUOTIENT of the finite vertical
algebra is finite, so its cardinality is meaningful even at bad
reduction and nonreduced special fibres. -/
theorem numberFieldVerticalQuotient_localResidueFinite
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (q : PrimeSpectrum
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v)) :
    Finite
      (Localization.AtPrime q.asIdeal ⧸
        IsLocalRing.maximalIdeal
          (Localization.AtPrime q.asIdeal)) := by
  letI : Finite (Localization.AtPrime q.asIdeal) :=
    numberFieldVerticalQuotient_localFinite (B := B) v q
  exact Finite.of_surjective
    (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)))
    Ideal.Quotient.mk_surjective

end ArithCoh.Faltings.Calculus
