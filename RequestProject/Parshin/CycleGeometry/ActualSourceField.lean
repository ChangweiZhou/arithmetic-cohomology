import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.SourceField
open Polynomial
abbrev Base := RatFunc ℚ
def numerator : ℚ[X] := -X^3-144*X
def denominator : ℚ[X] := X^2+16
def etaPolynomial : ℚ[X] := 3*X^2-144
def w : Base := algebraMap ℚ[X] Base numerator / algebraMap ℚ[X] Base denominator
def eta : Base := algebraMap ℚ[X] Base etaPolynomial

theorem numerator_degree : numerator.natDegree=3 := by unfold numerator; compute_degree!
theorem denominator_degree : denominator.natDegree=2 := by unfold denominator; compute_degree!
theorem eta_degree : etaPolynomial.natDegree=2 := by unfold etaPolynomial; compute_degree!

theorem numerator_ne : numerator ≠ 0 := by intro h; simpa [h] using numerator_degree
theorem denominator_ne : denominator ≠ 0 := by intro h; simpa [h] using denominator_degree
theorem etaPolynomial_ne : etaPolynomial ≠ 0 := by intro h; simpa [h] using eta_degree

theorem w_ne : w ≠ 0 := div_ne_zero
  (by simpa using (IsFractionRing.injective ℚ[X] Base).ne numerator_ne)
  (by simpa using (IsFractionRing.injective ℚ[X] Base).ne denominator_ne)
theorem eta_ne : eta ≠ 0 := by simpa [eta] using (IsFractionRing.injective ℚ[X] Base).ne etaPolynomial_ne

theorem w_degree : w.intDegree=1 := by
  unfold w
  rw [div_eq_mul_inv,RatFunc.intDegree_mul
    (by simpa using (IsFractionRing.injective ℚ[X] Base).ne numerator_ne)
    (inv_ne_zero (by simpa using (IsFractionRing.injective ℚ[X] Base).ne denominator_ne)),
    RatFunc.intDegree_inv,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
    numerator_degree,denominator_degree]
  norm_num

theorem odd_degree_nonsquare (f : Base) (hf : f ≠ 0) (hdeg : f.intDegree=1) (r : Base) : r^2 ≠ f := by
  intro h
  have hr : r ≠ 0 := by intro hz; apply hf; simpa [hz] using h.symm
  have hd := congrArg RatFunc.intDegree h
  rw [pow_two,RatFunc.intDegree_mul hr hr,hdeg] at hd
  omega

theorem w_nonsquare (r : Base) : r^2 ≠ w := odd_degree_nonsquare w w_ne w_degree r
instance source_nonsplit : Fact (∀ r : Base, r^2 ≠ w+0*r) := ⟨by simpa using w_nonsquare⟩
abbrev K := QuadraticAlgebra Base w 0

theorem eta_base_nonsquare (r : Base) : r^2 ≠ eta := by
  intro h
  have hi : IsIntegral ℚ[X] r := IsIntegral.of_pow (by decide : 0<2) (by
    rw [h]; exact isIntegral_algebraMap)
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : p^2=etaPolynomial := (IsFractionRing.injective ℚ[X] Base) (by simpa [map_pow,eta,hp] using h)
  have hv := congrArg (evalRingHom (0:ℚ)) he
  norm_num [etaPolynomial] at hv
  nlinarith [sq_nonneg (p.eval 0)]

theorem eta_over_w_degree : (eta/w).intDegree=1 := by
  rw [div_eq_mul_inv,RatFunc.intDegree_mul eta_ne (inv_ne_zero w_ne),
    RatFunc.intDegree_inv,w_degree]
  unfold eta
  rw [RatFunc.intDegree_polynomial,eta_degree]
  norm_num

theorem eta_over_w_nonsquare (r : Base) : r^2 ≠ eta/w :=
  odd_degree_nonsquare (eta/w) (div_ne_zero eta_ne w_ne) eta_over_w_degree r

def etaK : K := ⟨eta,0⟩
theorem eta_source_nonsquare (r : K) : r^2 ≠ etaK := by
  intro h
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [pow_two,etaK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hr hi
  have hz : r.re*r.im=0 := by linear_combination (1/2:Base)*hi
  rcases mul_eq_zero.mp hz with hreal | himag
  · apply eta_over_w_nonsquare r.im
    have hh : w*r.im^2=eta := by simpa [hreal,pow_two,mul_assoc] using hr
    apply (eq_div_iff w_ne).mpr
    linear_combination hh
  · apply eta_base_nonsquare r.re
    simpa [himag,pow_two] using hr
instance rm_nonsplit : Fact (∀ r : K, r^2 ≠ etaK+0*r) := ⟨by simpa using eta_source_nonsquare⟩
abbrev RMField := QuadraticAlgebra K etaK 0
end ArithCoh.Parshin.CycleGeometry.SourceField
