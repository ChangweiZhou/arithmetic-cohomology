import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymPetriEtale
open Polynomial

def quarticA : Polynomial ℚ := X^4-1
def quarticB : Polynomial ℚ := X^4-X-1

theorem quartics_coprime : IsCoprime quarticA quarticB := by
  refine ⟨X^3-1,-X^3,?_⟩
  unfold quarticA quarticB
  ring

theorem quarticA_separable : quarticA.Separable := by
  have hi : (C ((4:ℚ)⁻¹) : Polynomial ℚ)*C 4=1 := by rw [←map_mul]; norm_num
  refine ⟨-1,C (1/4)*X,?_⟩
  simp [quarticA,derivative_pow,derivative_sub]
  linear_combination X^4*hi

theorem quarticB_separable : quarticB.Separable := by
  have hi : (C ((283:ℚ)⁻¹) : Polynomial ℚ)*C 283=1 := by rw [←map_mul]; norm_num
  have h4 : (C (4:ℚ):Polynomial ℚ)=4 := C_eq_natCast 4
  have h283 : (C (283:ℚ):Polynomial ℚ)=283 := C_eq_natCast 283
  rw [h283] at hi
  refine ⟨C (1/283)*(-144*X^2+192*X-256),
    C (1/283)*(36*X^3-48*X^2+64*X-27),?_⟩
  simp [quarticB,derivative_pow,derivative_sub,h4]
  linear_combination hi

variable {R : Type*} [CommRing R]
def transverseQuartic (X Y Z : R) : R :=
  Z^4-X*Y*Z^2-2*X^2*Z^2+X^3*Y+X^4

theorem conic_substitution (x : R) :
    transverseQuartic 1 x (x^2)=(x^4-1)*(x^4-x-1) := by
  unfold transverseQuartic
  ring

/-- Equation-level canonical realization from the two square-root relations.
Smoothness and the canonical sheaf identification are separate producers. -/
theorem canonical_quadrics (x u v h : R) (hu : u^2=x^4-1)
    (hv : v^2=x^4-x-1) :
    h*(x^2*h)-(x*h)^2=0 ∧
    (v*h)^2-(x^2*h)^2+h*(x*h)+h^2=0 ∧
    (u*h)^2-(x^2*h)^2+h^2=0 := by
  constructor
  · ring
  constructor
  · linear_combination h^2*hv
  · linear_combination h^2*hu

/-- Cleared product descent identities, with no division in a coefficient ring. -/
theorem anti_invariant_products (u v h : R) :
    (v*h)^2=v^2*h^2 ∧ (u*h)^2=u^2*h^2 ∧
    (v*h)*(u*h)=(u*v)*h^2 := by
  constructor
  · ring
  constructor <;> ring

def quarticI (a b c d e : R) : R := 12*a*e-3*b*d+c^2
def quarticJ (a b c d e : R) : R :=
  72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3

theorem explicit_quartic_invariants :
    quarticI (1:ℚ) 0 0 0 (-1)= -12 ∧ quarticJ (1:ℚ) 0 0 0 (-1)=0 ∧
    quarticI (1:ℚ) 0 0 (-1) (-1)= -12 ∧ quarticJ (1:ℚ) 0 0 (-1) (-1)= -27 := by
  norm_num [quarticI,quarticJ]

/-- Binary-quartic invariant calculation for the example, in cleared form. -/
theorem quartic_j_values :
    (6912:ℚ)*(-12)^3/(4*(-12)^3-0^2)=1728 ∧
    (6912:ℚ)*(-12)^3/(4*(-12)^3-(-27)^2)=442368/283 := by norm_num
/-- Universal cleared Bezout certificate for B and its derivative. -/
theorem quarticB_derivative_certificate (x : R) :
    (-144*x^2+192*x-256)*(x^4-x-1)+
      (36*x^3-48*x^2+64*x-27)*(4*x^3-1)=283 := by ring

/-- Actual nonvanishing Jacobian minors at every affine point of the explicit
cover. The scheme-theoretic Jacobian criterion is not asserted here. -/
theorem affine_jacobian_minors {K : Type*} [Field K] [CharZero K]
    (x u v : K) (hu : u^2=x^4-1) (hv : v^2=x^4-x-1) :
    4*u*v ≠ 0 ∨ 8*x^3*v ≠ 0 ∨ 2*u*(4*x^3-1) ≠ 0 := by
  by_cases hu0 : u=0
  · have hA : x^4=1 := by rw [hu0] at hu; linear_combination -hu
    have hx : x ≠ 0 := by intro hx; norm_num [hx] at hA
    have hv0 : v ≠ 0 := by
      intro hv0
      rw [hv0] at hv
      have hz : x=0 := by linear_combination hA+hv
      exact hx hz
    exact Or.inr (Or.inl (by exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) hv0))
  · by_cases hv0 : v=0
    · have hB : x^4-x-1=0 := by rw [hv0] at hv; simpa using hv.symm
      have hd : 4*x^3-1 ≠ 0 := by
        intro hd
        have hc := quarticB_derivative_certificate x
        rw [hB,hd] at hc
        norm_num at hc
      exact Or.inr (Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) hu0) hd))
    · exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) hu0) hv0)

/-- The canonical model has a nonzero three-by-three Jacobian minor at
its points over infinity (z0=z1=0, z2 nonzero). -/
theorem infinity_jacobian_minor {K : Type*} [Field K] [CharZero K]
    (z2 p q : K) (hz : z2 ≠ 0) (hp : p^2=z2^2) (hq : q^2=z2^2) :
    4*z2*p*q ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    have he : z2^2=0 := by simpa using hp.symm
    exact (pow_ne_zero 2 hz) he
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hq
    have he : z2^2=0 := by simpa using hq.symm
    exact (pow_ne_zero 2 hz) he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) hp0) hq0
end ArithCoh.Parshin.PrymPetriEtale

#print axioms ArithCoh.Parshin.PrymPetriEtale.quartics_coprime
#print axioms ArithCoh.Parshin.PrymPetriEtale.quarticA_separable
#print axioms ArithCoh.Parshin.PrymPetriEtale.quarticB_separable
#print axioms ArithCoh.Parshin.PrymPetriEtale.conic_substitution
#print axioms ArithCoh.Parshin.PrymPetriEtale.canonical_quadrics
#print axioms ArithCoh.Parshin.PrymPetriEtale.anti_invariant_products
#print axioms ArithCoh.Parshin.PrymPetriEtale.quartic_j_values

#print axioms ArithCoh.Parshin.PrymPetriEtale.quarticB_derivative_certificate
#print axioms ArithCoh.Parshin.PrymPetriEtale.affine_jacobian_minors
#print axioms ArithCoh.Parshin.PrymPetriEtale.infinity_jacobian_minor

#print axioms ArithCoh.Parshin.PrymPetriEtale.explicit_quartic_invariants
