module

public import RequestProject.Faltings.Calculus.FiniteCartierIntersection
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length

/-!
# Faltings 1984, §2: proper Cartier intersections have finite length

The forward original-stalk intersection producer currently needs a
hypothesis that length_A A/(f,g) is not infinity. This file derives
that conclusion from the geometric PROPER-INTERSECTION condition:
the closed subscheme V(f,g) is zero-dimensional at the local stalk.

The proof is not a supplied finite-length field: it uses the pinned
Mathlib commutative-algebra theorem that a zero-dimensional
Noetherian ring is Artinian (Hopkins-Levitzki), restricts the Artinian
module along the *surjective original quotient map* A -> A/(f,g),
and then obtains finite module length from Artinian + Noetherian.

The Noetherian stalk and zero-dimensional quotient must still be
proved from the original finite-type regular arithmetic surface and
the fact that the two Cartier divisors meet properly. This lemma
does not quietly infer properness merely because f != g, and it
does not assert finite length on the invalid diagonal (f,f).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Mumford.SurfaceCartierIntersection

/-- Source §2 finiteness of an original two-Cartier intersection from
isolated, zero-dimensional intersection and Noetherianity.
Neither finite length nor Artinianity is an input. -/
theorem finiteCartierIntersectionLength_ne_top_of_zeroDim
    (A : Type*) [CommRing A] [IsNoetherianRing A]
    (f g : A)
    (hDim : Ring.KrullDimLE 0
      (A ⧸ intersectionIdeal A f g)) :
    finiteCartierIntersectionLength A f g ≠ ⊤ := by
  let I : Ideal A := intersectionIdeal A f g
  letI : Ring.KrullDimLE 0 (A ⧸ I) := hDim
  haveI : IsNoetherianRing (A ⧸ I) :=
    isNoetherianRing_of_surjective A (A ⧸ I) (Ideal.Quotient.mk I)
      (Ideal.Quotient.mk_surjective)
  haveI : IsArtinianRing (A ⧸ I) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hQuotient : Function.Surjective
      (algebraMap A (A ⧸ I)) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  haveI : IsArtinian A (A ⧸ I) :=
    isArtinian_of_surjective_algebraMap hQuotient
  haveI : IsNoetherian A (A ⧸ I) := inferInstance
  change Module.length A (A ⧸ I) ≠ ⊤
  exact Module.length_ne_top

/-- The same finiteness applies to the actual local ring at a
scheme-theoretic point, with NO synthetic intersection matrix.
The only geometric conditions are Noetherianity and a
zero-dimensional quotient of the two genuine Cartier equations. -/
theorem finiteCartierIntersectionAt_ne_top_of_zeroDim
    (X : AlgebraicGeometry.Scheme) (x : X)
    (f g : X.presheaf.stalk x)
    [IsNoetherianRing (X.presheaf.stalk x)]
    (hDim : Ring.KrullDimLE 0
      ((X.presheaf.stalk x) ⧸
        intersectionIdeal (X.presheaf.stalk x) f g)) :
    finiteCartierIntersectionAt X x f g ≠ ⊤ := by
  exact finiteCartierIntersectionLength_ne_top_of_zeroDim
    (X.presheaf.stalk x) f g hDim

end ArithCoh.Faltings.Calculus
