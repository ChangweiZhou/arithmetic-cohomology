import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCommonCartierCharts
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierTransitions
import Mathlib.RingTheory.Ideal.Operations

/-!
# Product Cartier transition is the PRODUCT of the two TRUE original section transitions

The original universal double divisor on T=X_C×B is defined
by the GENUINE sheaf ideal I_D=I1 I2. This is NOT the reduced
union of its two support sections at a collision.

Previous work:
  - at every original point, a common affine Cartier chart
    with I1=(t1), I2=(t2), ID=(t1*t2);
  - every genuine regular generator change is by a UNIQUE unit;
  - the actual Submodule.mulMap' sends x⊗y to x*y, is a local
    isomorphism, and commutes with original affine restrictions.

This file proves the exact double-transition coefficient:

  t1' = u1*t1, t2' = u2*t2
  => t1'*t2' = (u1*u2)*(t1*t2).

It moreover proves that the UNIQUE independent unit u_D
relating the TWO actual product Cartier generators is
EXACTLY u1*u2, rather than an arbitrary scalar.

This is one of the two key original overlap identities
needed to recognize the line cocycle of I_D as the tensor
product of the two true ideal-line cocycles. It also
identifies determinant transition signs: the product
ideal has NO hidden exchange sign merely from multiplying
commutative Cartier factors; graded determinant signs
will still require their own explicit cohomology proof.

All statements hold for nonreduced and zero-divisor
ambient rings because each true Cartier generator is
non-zero-divisor, including on the diagonal.
No supplied transition coefficient appears in the
final original-geometric existential theorem.

Source only; no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open nonZeroDivisors

namespace ArithCoh.Archimedean

/-- The actual product of the two Cartier generator
changes has the expected unit as its coefficient,
without a rank/flatness hypothesis. -/
theorem regularCartierProductTransition
    (R : Type*) [CommRing R]
    (t1 t2 t1' t2' : R)
    (u1 u2 : Rˣ)
    (h1 : t1' = (u1 : R) * t1)
    (h2 : t2' = (u2 : R) * t2) :
    t1' * t2' = ((u1 * u2 : Rˣ) : R) * (t1 * t2) := by
  rw [h1, h2, Units.val_mul]
  ring

/-- When both original factors are regular, the unique
change-of-product-equation unit MUST equal the product
of their unique change-of-factor units. This excludes
spurious diagonal normalization factors. -/
theorem regularCartierProductTransition_unique
    (R : Type*) [CommRing R]
    (t1 t2 t1' t2' : R)
    (ht1 : t1 ∈ nonZeroDivisors R)
    (ht2 : t2 ∈ nonZeroDivisors R)
    (u1 u2 uD : Rˣ)
    (h1 : t1' = (u1 : R) * t1)
    (h2 : t2' = (u2 : R) * t2)
    (hD : t1' * t2' = (uD : R) * (t1 * t2)) :
    uD = u1 * u2 := by
  exact regularPrincipalGenerators_unit_unique
    R (t1 * t2) (t1' * t2')
    (cartierLeftMultiplication_injective R (t1 * t2)
      (mul_mem ht1 ht2))
    uD (u1 * u2) hD
    (regularCartierProductTransition R t1 t2 t1' t2' u1 u2 h1 h2)

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Given ANY two simultaneous true original Cartier frames
of the same FIRST and SECOND tautological section ideals
on the SAME genuine original affine open U, the frame change
of the ACTUAL double ideal I_D is the product of
the two uniquely produced regular-section units.

No transition unit is supplied in the theorem input. -/
theorem complexFibreOriginalOrderedDoubleCartierFrameChange
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t1 t2 t1' t2' : Γ(complexFibreOriginalOrderedDoubleTotal C σ,U))
    (ht1 : t1 ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ,U))
    (ht2 : t2 ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ,U))
    (hI1 : complexFibreOriginalOrderedAffineFirstIdeal C σ U =
      Ideal.span {t1})
    (hI2 : complexFibreOriginalOrderedAffineSecondIdeal C σ U =
      Ideal.span {t2})
    (hI1' : complexFibreOriginalOrderedAffineFirstIdeal C σ U =
      Ideal.span {t1'})
    (hI2' : complexFibreOriginalOrderedAffineSecondIdeal C σ U =
      Ideal.span {t2'}) :
    ∃ (u1 u2 : (Γ(complexFibreOriginalOrderedDoubleTotal C σ,U))ˣ),
      t1' = (u1 : Γ(complexFibreOriginalOrderedDoubleTotal C σ,U)) * t1 ∧
      t2' = (u2 : Γ(complexFibreOriginalOrderedDoubleTotal C σ,U)) * t2 ∧
      t1' * t2' =
        ((u1*u2 : (Γ(complexFibreOriginalOrderedDoubleTotal C σ,U))ˣ) :
          Γ(complexFibreOriginalOrderedDoubleTotal C σ,U)) * (t1*t2) ∧
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U =
        Ideal.span {t1*t2} ∧
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U =
        Ideal.span {t1'*t2'} := by
  obtain ⟨u1, hu1⟩ :=
    complexFibreOriginalOrderedFirstCartier_sameOpenUnit
      C σ U t1 t1' ht1 hI1 hI1'
  obtain ⟨u2, hu2⟩ :=
    complexFibreOriginalOrderedSecondCartier_sameOpenUnit
      C σ U t2 t2' ht2 hI2 hI2'
  refine ⟨u1, u2, hu1, hu2, ?_, ?_, ?_⟩
  · exact regularCartierProductTransition _
      t1 t2 t1' t2' u1 u2 hu1 hu2
  · rw [complexFibreOriginalOrderedAffineDouble_eq_mul, hI1, hI2,
      Ideal.span_singleton_mul_span_singleton]
  · rw [complexFibreOriginalOrderedAffineDouble_eq_mul, hI1', hI2',
      Ideal.span_singleton_mul_span_singleton]

end ArithCoh.Archimedean
