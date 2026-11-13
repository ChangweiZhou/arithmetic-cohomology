module

public import RequestProject.Faltings.Calculus.FiniteCartierIntersectionAdditivity
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# Faltings 1984 §2 — intersection as an additive valuation on Cartier equations

Fix an actual local equation `d` for a Cartier divisor on a scheme.  The
Cartier equations which remain nonzerodivisors on the geometric divisor
`A/(d)` form a multiplicative monoid.  On this domain the intersection
multiplicity with `d` is a genuine additive monoid character, built from
the quotient-module length and the independently proved exact sequence.
This is the precise local bilinearity component, not a supplied symmetric
pairing.  An arbitrary equation which is a zerodivisor mod `d` is not
silently included: that case has an excess-intersection issue.
-/

@[expose] public noncomputable section
open AlgebraicGeometry

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Mumford.SurfaceCartierIntersection

variable (A : Type*) [CommRing A]

/-- Equations cutting a Cartier divisor properly along `V(d)`.
This is a genuine multiplicative submonoid of the original local ring. -/
def regularCartierEquations (d : A) : Submonoid A where
  carrier := {f | IsRegular (Ideal.Quotient.mk (firstIdeal A d) f)}
  one_mem' := by
    change IsRegular (Ideal.Quotient.mk (firstIdeal A d) 1)
    simpa only [map_one] using (isRegular_one : IsRegular (1 : A ⧸ firstIdeal A d))
  mul_mem' := by
    intro f g hf hg
    change IsRegular (Ideal.Quotient.mk (firstIdeal A d) (f * g))
    simpa only [map_mul] using hf.mul hg

/-- The honest finite intersection multiplicity is additive when we
multiply the equations of Cartier divisors which meet the fixed `V(d)`
properly. `Multiplicative ℕ∞` is used only to express a monoid hom; its
underlying value is the actual quotient length. -/
noncomputable def regularCartierIntersectionValuation (d : A) :
    regularCartierEquations A d →* Multiplicative ℕ∞ where
  toFun f := Multiplicative.ofAdd (finiteCartierIntersectionLength A f.val d)
  map_one' := by
    change finiteCartierIntersectionLength A 1 d = 0
    apply (finiteCartierIntersectionLength_eq_zero_iff A 1 d).mpr
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span (by simp)
  map_mul' := by
    intro f g
    change finiteCartierIntersectionLength A (f.val * g.val) d =
      finiteCartierIntersectionLength A f.val d + finiteCartierIntersectionLength A g.val d
    exact finiteCartierIntersectionLength_mul_left A f.val g.val d g.property

end ArithCoh.Faltings.Calculus
