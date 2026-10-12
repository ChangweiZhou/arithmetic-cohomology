import RequestProject.Faltings.Calculus.ForwardVerticalComponentCartierLength
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Regular.Basic
import Mathlib.Data.Multiset.Basic

/-!
# Faltings §2: UFD geometry PRODUCES local component factorization

The previous local theorem needed an explicit regular-surface
factorization of a vertical uniformizer into the equations of its
irreducible components. To avoid making such a factorization an
independent synthetic assumption, this file constructs one from
the ORIGINAL local ring whenever it is a UFD.

Let A = O_(X,x), and let π be a NONZERO vertical uniformizer
equation. If A is an integral UFD, pinned Mathlib's
WfDvdMonoid.exists_factors actually PRODUCES a finite multiset
f of IRREDUCIBLE ring elements and a unit u such that
   π = f.prod * u.

Flatness of the horizontal divisor ensures π is a
nonzerodivisor in A/(e). Therefore every factor is
nonzerodivisor modulo e. Iterating the EXISTING Cartier
restriction exact sequence yields

   length_A A/(e,π) =
      Σ_(t in f, with multiplicities) length_A A/(e,t).

Repeated factors are preserved by the multiset. This is the
UFD algebraic mechanism behind multiplicities of an actual
vertical Weil divisor; it does NOT yet identify an
irreducible ring element t with a global height-one
irreducible vertical component of X, a separate scheme
codimension-one geometry obligation.

No global pairing, local length, or factorization equation
is assumed as a proof premise.

Source WIP: pinned Lean compilation and kernel verification pending.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {A : Type*} [CommRing A]

/-- Induction along a multiset of ACTUAL local Cartier factors.
The single assumption is that their full product is regular in
A/(e); every individual factor is automatically regular.
This makes the use of the existing exact Cartier additivity
theorem sound even for repeated factors and nilpotent
intersection quotients. -/
theorem finiteCartierIntersectionLength_multisetProd_right
    (e : A) (f : Multiset A)
    (hReg : IsRegular
      (Ideal.Quotient.mk (firstIdeal A e) f.prod)) :
    finiteCartierIntersectionLength A e f.prod =
      (f.map (fun t => finiteCartierIntersectionLength A e t)).sum := by
  induction f using Multiset.induction_on with
  | empty =>
      simpa only [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero] using
        finiteCartierIntersectionLength_one_right (A := A) e
  | @cons t f ih =>
      have hRegProd :
          IsRegular
            (Ideal.Quotient.mk (firstIdeal A e)
              (t * f.prod)) := by
        simpa only [Multiset.prod_cons] using hReg
      have hRegProductImage :
          IsRegular
            (Ideal.Quotient.mk (firstIdeal A e) t *
              Ideal.Quotient.mk (firstIdeal A e) f.prod) := by
        simpa only [map_mul] using hRegProd
      have ht :
          IsRegular (Ideal.Quotient.mk (firstIdeal A e) t) :=
        hRegProductImage.of_mul_left
      have hf :
          IsRegular (Ideal.Quotient.mk (firstIdeal A e) f.prod) :=
        hRegProductImage.of_mul_right
      simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      calc
        finiteCartierIntersectionLength A e (t * f.prod) =
            finiteCartierIntersectionLength A e (f.prod * t) := by rw [mul_comm]
        _ = finiteCartierIntersectionLength A e f.prod +
              finiteCartierIntersectionLength A e t :=
          finiteCartierIntersectionLength_mul_right A e f.prod t ht
        _ = finiteCartierIntersectionLength A e t +
              (f.map (fun a => finiteCartierIntersectionLength A e a)).sum := by
          rw [ih hf]
          exact add_comm _ _

/-- TRUE UFD FACTORIZATION plus horizontal regularity implies
componentwise local Cartier length decomposition. The finite
multiset f is CONSTRUCTED by pinned Mathlib factorization:
there is no extra hFactors parameter to this theorem. -/
theorem finiteCartierIntersectionLength_UFD_factors
    [IsDomain A] [UniqueFactorizationMonoid A]
    (e π : A) (hπNonzero : π ≠ 0)
    (hπRegular :
      IsRegular (Ideal.Quotient.mk (firstIdeal A e) π)) :
    ∃ f : Multiset A,
      (∀ t ∈ f, Irreducible t) ∧
      finiteCartierIntersectionLength A e π =
        (f.map (fun t => finiteCartierIntersectionLength A e t)).sum := by
  obtain ⟨f, hIrred, hAssociated⟩ :=
    WfDvdMonoid.exists_factors π hπNonzero
  obtain ⟨u : Aˣ, hu : f.prod * (u : A) = π⟩ := hAssociated
  have hf :
      IsRegular (Ideal.Quotient.mk (firstIdeal A e) f.prod) := by
    have h :
        IsRegular
          (Ideal.Quotient.mk (firstIdeal A e)
            (f.prod * (u : A))) := by
      rw [hu]
      exact hπRegular
    have h' :
        IsRegular
          (Ideal.Quotient.mk (firstIdeal A e) f.prod *
            Ideal.Quotient.mk (firstIdeal A e) (u : A)) := by
      simpa only [map_mul] using h
    exact h'.of_mul_left
  refine ⟨f, hIrred, ?_⟩
  calc
    finiteCartierIntersectionLength A e π =
        finiteCartierIntersectionLength A e (f.prod * (u : A)) := by rw [hu]
    _ = finiteCartierIntersectionLength A e ((u : A) * f.prod) := by
      rw [mul_comm]
    _ = finiteCartierIntersectionLength A e f.prod :=
      finiteCartierIntersectionLength_unit_right A u e _
    _ = (f.map (fun t => finiteCartierIntersectionLength A e t)).sum :=
      finiteCartierIntersectionLength_multisetProd_right e f hf

end ArithCoh.Faltings.Calculus
