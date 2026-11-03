import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.Tactic

/-! Actual characteristic-zero polynomial radical bound; no number-field
conjecture or Mason--Stothers input is used. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.SzpiroShadow
open Polynomial UniqueFactorizationMonoid EuclideanDomain
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]

def shadowPolynomial (P : k[X]) : k[X] := 256*P^3-27

lemma constant_coprime (a : k) (ha : a≠0) (P : k[X]) : IsCoprime (C a) P := by
  obtain ⟨u,hu⟩ := (isUnit_C.mpr ha.isUnit : IsUnit (C a))
  refine ⟨↑u⁻¹,0,?_⟩
  rw [← hu]
  simp

lemma shadow_coprime (P : k[X]) : IsCoprime (shadowPolynomial P) P := by
  have h : IsCoprime (-27 : k[X]) P := by
    simpa using constant_coprime (-27 : k) (by norm_num) P
  have h' := h.add_mul_right_left (256*P^2)
  convert h' using 1 <;> unfold shadowPolynomial <;> ring

lemma shadow_derivative (P : k[X]) :
    (shadowPolynomial P).derivative=768*P^2*P.derivative := by
  simp [shadowPolynomial,derivative_sub,derivative_mul,derivative_pow,C_ofNat]
  ring

lemma shadow_degree (P : k[X]) (hP : 0<P.natDegree) :
    (shadowPolynomial P).natDegree=3*P.natDegree := by
  have h : (256*P^3 : k[X]).natDegree=3*P.natDegree := by
    rw [show (256 : k[X])=C (256:k) by simp only [C_ofNat],natDegree_C_mul (by norm_num),natDegree_pow]
  unfold shadowPolynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h];simp;omega),h]

/-- Repeated-root factor divides P', by coprime cancellation in the actual
polynomial ring. This suffices without a pre-supplied gcd identity. -/
lemma shadow_divRadical_dvd (P : k[X]) :
    divRadical (shadowPolynomial P) ∣ P.derivative := by
  have hc := (shadow_coprime P).of_isCoprime_of_dvd_left (divRadical_dvd_self _)
  have hu : IsCoprime (divRadical (shadowPolynomial P)) (768 : k[X]) := by
    simpa using (constant_coprime (768:k) (by norm_num) (divRadical (shadowPolynomial P))).symm
  have hcop := hu.mul_right (hc.pow_right (n:=2))
  apply hcop.dvd_of_dvd_mul_left
  rw [← shadow_derivative]
  exact divRadical_dvd_derivative _

/-- Sharp universal lower bound on the actual polynomial radical. -/
theorem function_field_radical_degree (P : k[X]) (hP : 0<P.natDegree) :
    2*P.natDegree+1≤(radical (shadowPolynomial P)).natDegree := by
  have hg : shadowPolynomial P≠0 := by
    intro hz
    have := shadow_degree P hP
    rw [hz,natDegree_zero] at this
    omega
  have hd : P.derivative≠0 := by
    intro hz
    have : P.natDegree=0 := natDegree_eq_zero_of_derivative_eq_zero hz
    omega
  have hbound := (natDegree_le_of_dvd (shadow_divRadical_dvd P) hd).trans (natDegree_derivative_le P)
  have hsum : (radical (shadowPolynomial P)).natDegree+
      (divRadical (shadowPolynomial P)).natDegree=3*P.natDegree := by
    rw [← natDegree_mul radical_ne_zero (divRadical_ne_zero hg),radical_mul_divRadical,
      shadow_degree P hP]
  omega
end ArithCoh.Parshin.SzpiroShadow
