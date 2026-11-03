import RequestProject.Parshin.PicardInvariantNormalization2.QuadraticModel
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeWeierstrass
open Polynomial PicardInvariantNormalization2
variable {R : Type*} [CommRing R]
def integralNodePolynomial (s : R) : Polynomial (PowerSeries R) :=
  X^2-C PowerSeries.X*X+C (PowerSeries.C s)
lemma integralNodePolynomial_monic (s : R) : (integralNodePolynomial s).Monic := by
  have hh : (X^2 + (-C (PowerSeries.X : PowerSeries R)*X+C (PowerSeries.C s))).Monic := by
    apply monic_X_pow_add
    compute_degree!
  convert hh using 1 <;> simp only [integralNodePolynomial] <;> ring
lemma integralNodePolynomial_map (s : R) :
    (integralNodePolynomial s).map (algebraMap (PowerSeries R) (FractionRing (PowerSeries R))) =
      quadraticNodePolynomial s := by
  simp [integralNodePolynomial,quadraticNodePolynomial]
variable [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
/-- Domain of the actual integral polynomial root algebra, not merely its
fraction-field base change. Completeness is not needed for this step. -/
theorem integralNodePolynomial_irreducible (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0) :
    Irreducible (integralNodePolynomial s) := by
  apply (integralNodePolynomial_monic s).isPrimitive.irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective (PowerSeries R) (FractionRing (PowerSeries R)))
  rw [integralNodePolynomial_map]
  exact quadraticNodePolynomial_irreducible s hs hm hchar

theorem integral_root_algebra_domain (s : R) (hs : s ≠ 0)
    (hm : s ∈ IsLocalRing.maximalIdeal R) (hchar : (2 : R) ≠ 0) :
    IsDomain (AdjoinRoot (integralNodePolynomial s)) :=
  AdjoinRoot.isDomain_of_prime (integralNodePolynomial_irreducible s hs hm hchar).prime
end ArithCoh.Parshin.PicardNodeWeierstrass
