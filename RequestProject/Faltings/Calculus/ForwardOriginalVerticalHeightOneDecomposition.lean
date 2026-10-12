import RequestProject.Faltings.Calculus.ForwardOriginalVerticalHeightOneFactors
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalUFDFactorSum
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Faltings 1984 §2: original surface vertical equation decomposes into HEIGHT-ONE local primes

This file closes the NEXT forward dependency after the original
horizontal-vs-whole-vertical-fibre length formula:

Under an honest integral-UFD hypothesis on the ORIGINAL
Noetherian surface stalk A = O_(X,x) at a point of
W_v = (E.ι ≫ C.f).fiber(v), the original base-uniformizer
equation π factors into finitely many irreducibles, and each
factor defines a genuine height-one prime ideal in A.

The relative effective Cartier divisor E is already finite FLAT
over Spec(O_K) in the actual DRR source, so regularity of the base
uniformizer on A/(e) is derived, not assumed.

The resulting source-shaped factorization is:
  ∃ f : Multiset A,
    (∀ t∈f, IsPrime((t)) ∧ height((t))=1) ∧
    length_A(A/(I_E + I_v)) = Σ_(t∈f) length_A(A/(e,t)).

This treats multiplicities by repeated factors and does not
drop bad-reduction nilpotents or impose κ(x)=κ(v).

The still-open geometric bridge is *globalization*: matching
these genuine LOCAL height-one prime ideals to scheme-theoretic
codimension-one points and gluing their multiplicities across
surface charts. Neither projective flatness alone nor the
original DRR record implies regularity/UFD of X, so this module
keeps exactly those true hypotheses.

Lean SOURCE DRAFT: compile/kernel checks not performed per user's
focus on forward mathematical development.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- At a TRUE H×V point, produce a finite multiset of
*height-one prime ideals in the ORIGINAL arithmetic surface
stalk* whose multiplicities give the exact local intersection
length with the original whole vertical fibre.

No component chart, kernel-to-length equality or factorization
is supplied. Only the actual two Cartier local equations and
the original base-scalar identification are inputs. -/
theorem originalHorizontalVertical_localLength_eq_heightOneFactorSum
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    [IsDomain (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))]
    (h π : C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))
    (r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f)
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)))
    (hr : IsRegular r)
    (hHorizontal :
      RingHom.ker (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) h)
    (hVertical :
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) π)
    (hπBase :
      (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom π =
      ((E.ι ≫ C.f).stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom r)
    (hπNonzero : π ≠ 0) :
    ∃ f : Multiset (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z)),
      (∀ t ∈ f,
        (Ideal.span ({t} : Set
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z)))).IsPrime ∧
        (Ideal.span ({t} : Set
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z)))).height = 1) ∧
      originalHorizontalVertical_localIntersectionLength C E
        (originalFiniteBasePrime v) z =
        (f.map (fun t =>
          finiteCartierIntersectionLength
            (C.X.presheaf.stalk
              (originalHorizontalVerticalMeetingImmersion C E
                (originalFiniteBasePrime v) z)) h t)).sum := by
  let x := originalHorizontalVerticalMeetingImmersion C E
    (originalFiniteBasePrime v) z
  obtain ⟨f, hfIrred, hfLength⟩ :=
    originalHorizontalVertical_localLength_eq_UFDfactorSum
      C E v z h π r hr hHorizontal hVertical hπBase hπNonzero
  refine ⟨f, ?_, hfLength⟩
  intro t ht
  have htIrred := hfIrred t ht
  have htPrime : Prime t :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp htIrred
  have hIdealPrime : (Ideal.span ({t} : Set (C.X.presheaf.stalk x))).IsPrime :=
    (Ideal.span_singleton_prime (I := (⊥ : Ideal (C.X.presheaf.stalk x)))
      htIrred.ne_zero).mpr htPrime
  exact ⟨hIdealPrime,
    originalSurface_irreducibleVerticalFactor_heightOne C x t htIrred⟩

end ArithCoh.Faltings.Calculus
