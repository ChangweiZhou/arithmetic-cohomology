module

public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 Theorem 9(a), p.423: actual low-image-degree locus
## A concrete test: degree-two divisors for t ↦ t² on P¹

The source says that sections whose divisor has image degree strictly
smaller than its own degree form a PROPER algebraic subset of the full
linear system. It is dangerous to posit that conclusion as 'hProper'.

Here is a genuine algebraic calculation supporting that mechanism,
rather than an abstract 'proper subset' assumption:

For a monic quadratic divisor f(T) = T² + aT + b over a field of
characteristic !=2, two distinct points x and -x above the same
nonbranch image t=x² belong to its divisor only if a=0.
Conversely, a=0 is attainable by f=T²-1 with roots ±1.
Thus the collision incidence projected to the affine coefficient space
(a,b) is EXACTLY the hyperplane a=0. It is proper, e.g. a=1,b=0.

This is the degree-2/Kummer-model analog of Theorem 9(a)'s actual
bad-image algebraic locus.  It does not prove properness for the
original general genus-g' linear series, for which the incidence
dimension/projection and basepoint-separation remain open.

No assumed properness, no numerical Hodge, no Riemann--Roch, no
scheme structure concealed in a data record.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- The two evaluations at points exchanged by the involution on the
quadratic cover t ↦ t². -/
def quadraticSectionValue {K : Type*} [CommRing K]
    (a b x : K) : K := x*x + a*x + b

/-- Over characteristic not 2, any collision of two DISTINCT points
x and -x in a degree-two divisor forces the linear coefficient to
vanish. This conclusion is derived from subtraction of evaluations. -/
theorem quadratic_collision_forces_linear_coeff_zero
    {K : Type*} [Field K]
    (a b x : K) (hTwo : (2 : K) ≠ 0)
    (hx : x ≠ 0)
    (hPlus : quadraticSectionValue a b x = 0)
    (hMinus : quadraticSectionValue a b (-x) = 0) :
    a = 0 := by
  have hDifference :
      (2 : K) * a * x =
        quadraticSectionValue a b x -
          quadraticSectionValue a b (-x) := by
    unfold quadraticSectionValue
    ring
  rw [hPlus, hMinus, sub_self] at hDifference
  have ha2 : (2 : K) * a = 0 :=
    (mul_eq_zero.mp hDifference).resolve_right hx
  exact (mul_eq_zero.mp ha2).resolve_left hTwo

/-- The BAD-IMAGE incidence in the original 2-dimensional affine
space of coefficients is EXACTLY the proper hyperplane a=0.
The witness b=-1,x=1 is constructed and both section equations
are verified, not assumed. -/
theorem quadratic_bad_image_locus_iff_linear_coeff_zero
    {K : Type*} [Field K]
    (hTwo : (2 : K) ≠ 0)
    (a : K) :
    (∃ b x : K, x ≠ 0 ∧
      quadraticSectionValue a b x = 0 ∧
      quadraticSectionValue a b (-x) = 0) ↔ a = 0 := by
  constructor
  · rintro ⟨b, x, hx, hPlus, hMinus⟩
    exact quadratic_collision_forces_linear_coeff_zero
      a b x hTwo hx hPlus hMinus
  · intro ha
    subst a
    refine ⟨-1, 1, one_ne_zero, ?_, ?_⟩
    · simp [quadraticSectionValue]
    · simp [quadraticSectionValue]

/-- A concrete polynomial (T²+T+b) outside the bad-image locus.
This proves the bad locus is NOT all of the coefficient space. -/
theorem quadratic_bad_image_locus_proper
    {K : Type*} [Field K]
    (hTwo : (2 : K) ≠ 0) (b : K) :
    ¬ ∃ x : K, x ≠ 0 ∧
      quadraticSectionValue (1 : K) b x = 0 ∧
      quadraticSectionValue (1 : K) b (-x) = 0 := by
  rintro ⟨x, hx, hPlus, hMinus⟩
  have hOne : (1 : K) = 0 :=
    quadratic_collision_forces_linear_coeff_zero
      (1 : K) b x hTwo hx hPlus hMinus
  exact one_ne_zero hOne

end ArithCoh.Faltings.Calculus
