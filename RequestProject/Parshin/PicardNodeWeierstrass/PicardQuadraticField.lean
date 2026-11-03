import RequestProject.Parshin.PicardNodeWeierstrass.QuadraticFractionEmbedding
import RequestProject.Parshin.PicardInvariantNormalization2.QuadraticModel
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Picard's actual quadratic fraction algebra is a field

The monic quadratic's no-root theorem has already been proved by the
nonsquare discriminant. Transport it to the actual two-coordinate
QuadraticAlgebra over the coefficient fraction field.

This is the precise field needed for the integral-closure proof. No
normality instance is assumed for the quadratic order or SeriesNode.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open PicardInvariantNormalization2

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsPrincipalIdealRing R]

/-- Irreducibility of the constructed Picard quadratic equation, in the
coordinate form used by QuadraticAlgebra's field instance. -/
theorem picard_quadratic_fraction_no_root
    (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0)
    (x : FractionRing (PowerSeries R)) :
    x^2 ≠
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (-PowerSeries.C s) +
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) PowerSeries.X * x := by
  intro hx
  apply quadraticNodePolynomial_no_root s hs hm hchar x
  change Polynomial.eval x (quadraticNodePolynomial s) = 0
  unfold quadraticNodePolynomial
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  simp only [map_neg] at hx
  linear_combination hx

/-- The genuine base-changed Picard quadratic algebra is a field. The
denominator/squarefree route can therefore work in this explicit field
rather than postulating an unrelated field extension. -/
def picard_quadratic_fraction_field
    (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0) :
    Field (QuadraticFracTarget
      (-(PowerSeries.C s)) (PowerSeries.X : PowerSeries R)) := by
  letI : Fact (∀ x : FractionRing (PowerSeries R),
      x^2 ≠
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) (-PowerSeries.C s) +
      algebraMap (PowerSeries R) (FractionRing (PowerSeries R)) PowerSeries.X * x) :=
    ⟨by intro x; simpa only [map_neg] using picard_quadratic_fraction_no_root s hs hm hchar x⟩
  exact inferInstance

/-- Consequently the *constructed quadratic order* is an integral domain
by its actual coordinatewise embedding into the proved field. -/
theorem picard_quadratic_order_domain
    (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R)
    (hchar : (2 : R) ≠ 0) :
    IsDomain (QuadraticAlgebra (PowerSeries R)
      (-(PowerSeries.C s)) PowerSeries.X) := by
  letI : Field (QuadraticFracTarget
      (-(PowerSeries.C s)) (PowerSeries.X : PowerSeries R)) :=
    picard_quadratic_fraction_field s hs hm hchar
  exact Function.Injective.isDomain
    (quadraticFracRingHom (-(PowerSeries.C s)) (PowerSeries.X : PowerSeries R))
    (quadraticFracRingHom_injective (-(PowerSeries.C s)) (PowerSeries.X : PowerSeries R))

end ArithCoh.Parshin.PicardNodeWeierstrass
