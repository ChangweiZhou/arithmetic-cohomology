import RequestProject.Faltings.Calculus.ForwardOriginalVerticalWeilPrimeSupport
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Faltings 1984 forward §2: actual geometric points from local height-one primes

A local Weil factor t in O_(X,x) gives a PRIME IDEAL (t). In
order to compare factors at different closed points, these must
be sent to the GLOBAL scheme X, not regarded as an arbitrary
prime-label table.

PINNED Mathlib already constructs the canonical morphism

    fromSpecStalk x : Spec(O_(X,x)) → X,

and proves it is a preimmersion, with image the generizations
of x. This file extracts THREE source-geometric consequences:

1. Every prime of O_(X,x) gives a genuine point of X, and
   the point specializes to x.
2. DISTINCT local primes give DISTINCT points in X. This is
   injectivity of the actual preimmersion, NOT an arbitrary
   choice of global component labels.
3. For ANY morphism f:X→S, a local prime p containing the
   pullback of the maximal ideal of O_(S,f(x)) defines a
   genuine point y of X with f(y)=f(x). This is derived from
   the actual commutative square of stalk schemes and
   maximality in the local base ring.

In the number-field application S=Spec(O_K), the last result
means that the local height-one factors of a genuine vertical
uniformizer are automatically GLOBAL POINTS ABOVE v.

The remaining codimension-one comparison and independence
from the choice of specialization point are separate geometric
tasks: they are not encoded as assumptions of these lemmas.

Source-level Lean WIP. No compilation/kernel verification per
the user's directive to continue mathematical development.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Faltings.Calculus

/-- Actual ORIGINAL global point of X represented by a prime
in its genuine local ring at x. -/
noncomputable def surfaceStalkPrime_globalPoint
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) : X :=
  X.fromSpecStalk x p

/-- The local prime's original scheme point GENERIZES x.
This is precisely the pinned Mathlib fromSpecStalk
specialization theorem, with no chosen local affine chart. -/
theorem surfaceStalkPrime_globalPoint_specializes
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    surfaceStalkPrime_globalPoint X x p ⤳ x := by
  have h :=
    ((IsLocalRing.specializes_closedPoint p).map
      (X.fromSpecStalk x).continuous)
  simpa only [surfaceStalkPrime_globalPoint,
    Scheme.fromSpecStalk_closedPoint] using h

/-- Two DISTINCT local height-one prime IDEALS give distinct
global scheme points. No global divisor index or bijection
is assumed: the canonical map from Spec(O_X,x) is already a
preimmersion in pinned Mathlib. -/
theorem surfaceStalkPrime_globalPoint_injective
    (X : Scheme) (x : X) :
    Function.Injective (surfaceStalkPrime_globalPoint X x) := by
  letI : IsPreimmersion (X.fromSpecStalk x) := inferInstance
  exact (X.fromSpecStalk x).isEmbedding.injective

/-- A local prime p above the maximal ideal of the STRUCTURAL
BASE STALK O_(S,f(x)) maps to the SAME base point f(x).

This is the exact bridge from stalk-local component ideals
to points of the true special fibre of X. The argument
uses the real square
  Spec(O_X,x) --Spec(f_x)--> Spec(O_S,f(x))
        |                          |
        v                          v
        X -------- f ------------> S
and the fact that a prime containing a maximal ideal is
that maximal ideal. No fibre-support conclusion is a premise. -/
theorem surfaceStalkPrime_globalPoint_over_base
    {X S : Scheme} (f : X ⟶ S)
    (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x))
    (hover :
      IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)) ≤
        (p.comap (f.stalkMap x).hom).asIdeal) :
    f (surfaceStalkPrime_globalPoint X x p) = f x := by
  let q : PrimeSpectrum (S.presheaf.stalk (f x)) :=
    p.comap (f.stalkMap x).hom
  have hq : q.asIdeal = IsLocalRing.maximalIdeal
      (S.presheaf.stalk (f x)) := by
    exact (Ideal.IsMaximal.eq_of_le
      (IsLocalRing.maximalIdeal.isMaximal
        (S.presheaf.stalk (f x)))
      q.asIdeal.ne_top hover).symm
  have hqPoint :
      q = IsLocalRing.closedPoint (S.presheaf.stalk (f x)) := by
    apply PrimeSpectrum.ext
    exact hq
  have hcommute :
      (Spec.map (f.stalkMap x) ≫ S.fromSpecStalk (f x)) p =
        (X.fromSpecStalk x ≫ f) p :=
    congrArg
      (fun g : Spec (X.presheaf.stalk x) ⟶ S => g p)
      (Scheme.SpecMap_stalkMap_fromSpecStalk f)
  calc
    f (surfaceStalkPrime_globalPoint X x p) =
        (S.fromSpecStalk (f x)) q := by
      simpa only [surfaceStalkPrime_globalPoint,
        Scheme.Hom.comp_apply, q, Spec.map_apply] using hcommute.symm
    _ = f x := by
      rw [hqPoint, Scheme.fromSpecStalk_closedPoint]

/-- A single element r generating the maximal ideal of the
base local ring is sufficient to check that a local prime
defines a VERTICAL global component. In the arithmetic
application r is the original Dedekind local uniformizer.
Only the principality of the *base* maximal ideal is needed. -/
theorem surfaceStalkPrime_globalPoint_over_base_of_uniformizer
    {X S : Scheme} (f : X ⟶ S)
    (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x))
    (r : S.presheaf.stalk (f x))
    (hr : IsLocalRing.maximalIdeal
      (S.presheaf.stalk (f x)) = Ideal.span {r})
    (hpr : (f.stalkMap x).hom r ∈ p.asIdeal) :
    f (surfaceStalkPrime_globalPoint X x p) = f x := by
  apply surfaceStalkPrime_globalPoint_over_base f x p
  rw [hr]
  apply Ideal.span_le.mpr
  intro a ha
  have har : a = r := Set.mem_singleton_iff.mp ha
  subst a
  exact hpr

end ArithCoh.Faltings.Calculus
