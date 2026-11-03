import RequestProject.Parshin.PicardInvariantNormalization2.QuadraticDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization2
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
local instance : Field (FractionRing (PowerSeries R)) := FractionRing.field (PowerSeries R)
local instance : DivisionRing (FractionRing (PowerSeries R)) := (FractionRing.field (PowerSeries R)).toDivisionRing

def quadraticNodePolynomial (s:R) : Polynomial (FractionRing (PowerSeries R)) :=
  Polynomial.X^2-Polynomial.C (algebraMap (PowerSeries R) _ PowerSeries.X)*Polynomial.X+
    Polynomial.C (algebraMap (PowerSeries R) _ (PowerSeries.C s))

lemma quadraticNodePolynomial_degree (s:R) : (quadraticNodePolynomial s).natDegree=2 := by
  unfold quadraticNodePolynomial
  compute_degree!

/-- Genuine generic quadratic domain criterion. Its identification with the
actual bivariate formal node is an unconstructed Weierstrass/coordinate bridge. -/
theorem quadraticNodePolynomial_no_root (s:R) (hs:s ≠ 0)
    (hm:s ∈ IsLocalRing.maximalIdeal R) (hchar:(2:R) ≠ 0)
    (x:FractionRing (PowerSeries R)) : ¬Polynomial.IsRoot (quadraticNodePolynomial s) x := by
  intro hx
  change Polynomial.eval x (quadraticNodePolynomial s)=0 at hx
  simp only [quadraticNodePolynomial,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] at hx
  apply nodeDiscriminant_fraction_not_square s hs hm hchar
  refine ⟨2*x-algebraMap (PowerSeries R) _ PowerSeries.X,?_⟩
  rw [nodeDiscriminant,map_sub,map_pow]
  have hc : PowerSeries.C (4*s)=(4:PowerSeries R)*PowerSeries.C s := by
    simp only [map_mul,map_ofNat]
  rw [hc,map_mul,map_ofNat]
  linear_combination 4*hx

theorem quadraticNodePolynomial_irreducible (s:R) (hs:s ≠ 0)
    (hm:s ∈ IsLocalRing.maximalIdeal R) (hchar:(2:R) ≠ 0) :
    Irreducible (quadraticNodePolynomial s) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadraticNodePolynomial_degree]; norm_num
  · exact quadraticNodePolynomial_no_root s hs hm hchar

theorem quadratic_generic_cover_domain (s:R) (hs:s ≠ 0)
    (hm:s ∈ IsLocalRing.maximalIdeal R) (hchar:(2:R) ≠ 0) :
    IsDomain (AdjoinRoot (quadraticNodePolynomial s)) :=
  AdjoinRoot.isDomain_of_prime (quadraticNodePolynomial_irreducible s hs hm hchar).prime
end ArithCoh.Parshin.PicardInvariantNormalization2
