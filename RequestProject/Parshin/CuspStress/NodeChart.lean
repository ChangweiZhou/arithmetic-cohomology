import Mathlib.Tactic

/-! Exact birational chart used in the cusp stress certificate. The inverse
coordinates are rational functions on the original curve, so this chart does
not silently replace it by the double cover x=u². The derivative certificate
is algebraic; constructing the completed local-ring isomorphism and stable
blowup still uses a geometric implicit-function argument outside this module. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.CuspStress
variable {K : Type*} [Field K] [CharZero K]

def rawQuartic (x : K) : K := x^4-8*x^3-16*x-4
def centeredEquation (beta c s x y tau : K) : K :=
  y^4-2*(beta+x)*y^2+c*x^3-s*x^4-tau*rawQuartic (beta+x)
def attachingEquation (beta c s u v A : K) : K :=
  u^6*A^4-2*(beta+u^2*A)*A^2+c*A^3-s*u^2*A^4-
    v^6*rawQuartic (beta+u^2*A)

theorem exact_attaching_chart (beta c s u v A : K) :
    centeredEquation beta c s (u^2*A) (u^3*A) ((u*v)^6) =
      u^6*attachingEquation beta c s u v A := by
  unfold centeredEquation attachingEquation rawQuartic
  ring

theorem attaching_center (beta c s : K) (hc : c ≠ 0) :
    attachingEquation beta c s 0 0 (2*beta/c) = 0 := by
  simp [attachingEquation]
  field_simp
  ring

/-- Actual derivative of the center polynomial, not a named formal partial. -/
theorem center_derivative (beta c : K) :
    (Polynomial.derivative
      (Polynomial.C c * Polynomial.X^3 - Polynomial.C (2*beta) * Polynomial.X^2)).eval
      (2*beta/c) = 4*beta^2/c := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow,
    div_eq_mul_inv]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp
    ring

theorem center_derivative_nonzero (beta c : K) (hb : beta ≠ 0) (hc : c ≠ 0) :
    (Polynomial.derivative
      (Polynomial.C c * Polynomial.X^3 - Polynomial.C (2*beta) * Polynomial.X^2)).eval
      (2*beta/c) ≠ 0 := by
  rw [center_derivative]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) hc

theorem birational_inverse (x y r : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    let u := y/x
    let v := r/u
    let A := x/u^2
    u^2*A=x ∧ u^3*A=y ∧ u*v=r := by
  dsimp
  field_simp
  simp

end ArithCoh.Parshin.CuspStress
