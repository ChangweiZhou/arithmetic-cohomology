import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOneB
open Polynomial

/-- The strict-transform equation in the explicit cusp chart. -/
def chartEquation {R : Type*} [CommRing R] (A v : R) : R := A^3-A^2-v^6

theorem cusp_chart_identity {R : Type*} [CommRing R] (z v A : R) :
    (z^2*A)^3-(z^3*A)^2-(z*v)^6=z^6*chartEquation A v := by
  unfold chartEquation;ring

def chartPolynomial {R : Type*} [CommRing R] (v : R) : R[X] := X^3-X^2-C (v^6)

lemma chart_polynomial_eval {R : Type*} [CommRing R] (v A : R) :
    (chartPolynomial v).eval A=chartEquation A v := by simp [chartPolynomial,chartEquation]

lemma chart_polynomial_derivative {R : Type*} [CommRing R] (v A : R) :
    (chartPolynomial v).derivative.eval A=3*A^2-2*A := by
  simp only [chartPolynomial,derivative_sub,derivative_C]
  simp;ring

/-- The actual Jacobian value, a unit at the chosen node chart point. -/
theorem chart_jacobian_at_node {R : Type*} [CommRing R] :
    (chartPolynomial (0:R)).derivative.eval 1=1 := by
  rw [chart_polynomial_derivative];ring

/-- An actual p-adic branch A=1 mod p is produced, uniformly for every prime.
This does not yet give a globally glued stable curve or a scheme isomorphism. -/
theorem hensel_chart_branch {p : ℕ} [Fact p.Prime] (v : ℤ_[p]) (hv : ‖v‖<1) :
    ∃ A : ℤ_[p], chartEquation A v=0 ∧ ‖A-1‖<1 ∧ IsUnit A ∧
      ‖3*A^2-2*A‖=1 ∧
      ∀ B : ℤ_[p], chartEquation B v=0 → ‖B-1‖<1 → B=A := by
  have he (A : ℤ_[p]) : (chartPolynomial v).aeval A=chartEquation A v := by
    simp [chartPolynomial,chartEquation]
  have hd (A : ℤ_[p]) : (chartPolynomial v).derivative.aeval A=3*A^2-2*A := by
    simp only [chartPolynomial,derivative_sub,derivative_C]
    simp [map_ofNat];ring
  have hseed : (chartPolynomial v).derivative.aeval (1:ℤ_[p])=1 := by rw [hd];ring
  have hs : ‖(chartPolynomial v).aeval (1:ℤ_[p])‖<
      ‖(chartPolynomial v).derivative.aeval (1:ℤ_[p])‖^2 := by
    rw [he,hd]
    norm_num [chartEquation,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hv (by decide)
  obtain ⟨A,hA,hclose,hder,huniq⟩ := hensels_lemma hs
  have hc : ‖A-1‖<1 := by simpa only [hseed,norm_one] using hclose
  have hnorm : ‖A‖=1 := by
    have hn := PadicInt.norm_add_eq_max_of_ne (show ‖A-1‖≠‖(1:ℤ_[p])‖ by simpa using hc.ne)
    simpa only [sub_add_cancel,norm_one,max_eq_right hc.le] using hn
  refine ⟨A,by rwa [he] at hA,hc,PadicInt.isUnit_iff.mpr hnorm,?_,?_⟩
  · simpa only [hseed,norm_one,hd] using hder
  · intro B hB hcB
    apply huniq B
    · rwa [he]
    · simpa only [hseed,norm_one] using hcB

/-- On the tail, the actual rational coordinates satisfy the elliptic equation. -/
theorem tail_equation {K : Type*} [Field K] {A v : K} (hv : v≠0)
    (hA : chartEquation A v=0) : (A/v^2)^3=(A/v^3)^2+1 := by
  unfold chartEquation at hA
  field_simp
  linear_combination hA

/-- Regular coefficients in the ring where A is a unit. The formula contains
no inverse of z or v, so it extends across the node z=v=0 in this chart ring. -/
def stableCoefficients {R : Type*} [CommRing R] (z v Ap : R) (A : Rˣ) : Fin 3→R :=
  ![v*(3*(A:R)-v*Ap)*(↑(A⁻¹):R)^2,
    z^2*(3*(A:R)-v*Ap)*(↑(A⁻¹):R),z*(3*(A:R)-v*Ap)*(↑(A⁻¹):R)]

/-- Clear-denominator identities deriving the candidate dualizing coefficients
from the tangent relation dz=z theta, dv=-v theta, dA=Ap dv. -/
theorem relative_tangent_coefficients {K : Type*} [Field K]
    (z v A Ap theta : K) :
    let dx := 3*z^2*A*(z*theta)+z^3*Ap*(-v*theta)
    (z*v)*dx=v*(3*A-v*Ap)*theta*z^4 ∧
    (z^3*A)*dx=z^2*(3*A-v*Ap)*theta*z^4*A ∧
    dx=z*(3*A-v*Ap)*theta*z^2 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  · ring
end ArithCoh.Parshin.IterationFortyOneB
