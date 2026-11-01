import RequestProject.Faltings.Calculus.ForwardVerticalFibreStalkArtinian
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Faltings 1984 §2: eliminate original H×V quotient dimension premise

Prior work derived finite module length of the original arithmetic
surface quotient from the zero-dimensionality premise
  KrullDimLE 0 (O_{X,x}/(I_E + I_v)).

ForwardVerticalStalkQuotientComparison instead constructs an ACTUAL
ring equivalence with the horizontal divisor's quotient, and
ForwardVerticalFibreStalkArtinian constructs the further comparison
with the original finite scheme fibre W=E_v under a single natural
base-change kernel equation.

This file DERIVES the formerly assumed geometric Krull dimension
bound from:
  1. the genuine original W is locally Artinian (Mathlib finite
     morphism fibre theorem);
  2. its actual stalk O_{W,z} is Artinian (Mathlib affine
     localization argument, already constructed);
  3. O_{X,x}/(I_E+I_v) ≃+* O_{W,z} (proved conditional only on
     the source-geometry kernel base-change identity);
  4. the original scheme stalk is Noetherian (already established);
  5. Mathlib's Artinian/noetherian dimension-zero equivalence.

NO local length, zero-dimensionality, arithmetic pairing or RR
value is assumed. The single hKernel predecessor is the exact
geometric equality of an image ideal with the kernel of the
fibre-stalk immersion. This is strictly earlier than Faltings's
numerical intersection formula.

Finally the existing original §2 residue-weighted finite sum can
be produced with no hZeroDim argument; the only remaining
numerical-validity precursor is finite residue fields on the
original vertical meeting points.

SOURCE DRAFT ONLY: compiler/kernel audit pending, no blanket
axioms, no root imports.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual original H×V quotient has Krull dimension zero
as a DERIVED THEOREM, conditional on the one explicit
Cartier-fibre stalk-kernel base-change identity. -/
theorem originalHorizontalVertical_localQuotient_zeroDim_of_fibreKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
    Ring.KrullDimLE 0
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
       (originalHorizontalVertical_localHorizontalIdeal C E
          (originalFiniteBasePrime v) z ⊔
        originalHorizontalVertical_localVerticalIdeal C E
          (originalFiniteBasePrime v) z)) := by
  let x := originalHorizontalVerticalMeetingImmersion C E
    (originalFiniteBasePrime v) z
  let J := originalHorizontalVertical_localHorizontalIdeal C E
      (originalFiniteBasePrime v) z ⊔
    originalHorizontalVertical_localVerticalIdeal C E
      (originalFiniteBasePrime v) z
  let e := originalHorizontalVertical_surfaceQuotientEquivFibreStalk
    C E v z hKernel
  letI : IsArtinianRing
      ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_isArtinian C E v z
  letI : IsArtinianRing (C.X.presheaf.stalk x ⧸ J) :=
    e.symm.surjective.isArtinianRing
  letI : IsNoetherianRing (C.X.presheaf.stalk x) :=
    projectiveCurve_stalk_noetherian C x
  letI : IsNoetherianRing (C.X.presheaf.stalk x ⧸ J) :=
    inferInstance
  exact isArtinianRing_iff_krullDimLE_zero.mp inferInstance

/-- Genuine source-shaped arithmetic H×V finite contribution
with its hZeroDim premise DISCHARGED by the original
fibre-stalk kernel comparison theorem.

The residue-field finiteness remains explicit: it prevents
Nat.card of an infinite field silently becoming zero.
No hLength, hDimensionZero or numerical pairing identity
is supplied by the caller. -/
noncomputable def originalHorizontalVertical_finiteContribution_of_fibreKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z)
    (hResidueFinite : ∀ z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v),
      Finite (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)))) : ℝ :=
  originalHorizontalVertical_finiteContribution
    C E (originalFiniteBasePrime v)
    (fun z =>
      originalHorizontalVertical_localQuotient_zeroDim_of_fibreKernel
        C E v z (hKernel z))
    hResidueFinite

end ArithCoh.Faltings.Calculus
