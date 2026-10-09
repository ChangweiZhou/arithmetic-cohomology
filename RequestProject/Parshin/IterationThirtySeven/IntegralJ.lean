import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Actual equations and discriminants of the integral-j cyclic quartic.
Smoothness is recorded as the proved Jacobian-coordinate condition;
stable reduction and Arakelov metric identifications are separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtySeven
section Ring
variable {k : Type*} [CommRing k]

def coefficientA (j : k) : k := -3 * j * (j - 1728)
def coefficientB (j : k) : k := -2 * j * (j - 1728) ^ 2
def ellipticDiscriminant (j : k) : k :=
  -16 * (4 * coefficientA j ^ 3 + 27 * coefficientB j ^ 2)
def cubic (j x : k) : k := x ^ 3 + coefficientA j * x + coefficientB j

theorem ellipticDiscriminant_formula (j : k) :
    ellipticDiscriminant j = 2985984 * j ^ 2 * (j - 1728) ^ 3 := by
  unfold ellipticDiscriminant coefficientA coefficientB
  ring

theorem cubic_discriminant_formula (j : k) :
    -4 * coefficientA j ^ 3 - 27 * coefficientB j ^ 2 =
      186624 * j ^ 2 * (j - 1728) ^ 3 := by
  unfold coefficientA coefficientB
  ring

def planeEquation (j x y : k) : Polynomial k :=
  Polynomial.C (y ^ 4) - Polynomial.C (x ^ 3) * Polynomial.X -
    Polynomial.C (coefficientA j * x) * Polynomial.X ^ 3 -
    Polynomial.C (coefficientB j) * Polynomial.X ^ 4

theorem infinity_gradient (j : k) :
    ((planeEquation j 1 0).derivative).eval 0 = -1 := by
  simp [planeEquation, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

theorem elliptic_quotient_equation (j x y : k) (h : y ^ 4 = cubic j x) :
    (y ^ 2) ^ 2 = cubic j x := by rw [← h]; ring

end Ring

section Field
variable {k : Type*} [Field k] [CharZero k]

theorem ellipticDiscriminant_ne_zero {j : k} (hj : j ≠ 0) (hu : j ≠ 1728) :
    ellipticDiscriminant j ≠ 0 := by
  rw [ellipticDiscriminant_formula]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hj))
    (pow_ne_zero _ (sub_ne_zero.mpr hu))

theorem elliptic_j_parameter {j : k} (hj : j ≠ 0) (hu : j ≠ 1728) :
    1728 * (4 * coefficientA j ^ 3) /
      (4 * coefficientA j ^ 3 + 27 * coefficientB j ^ 2) = j := by
  have hd : 4 * coefficientA j ^ 3 + 27 * coefficientB j ^ 2 ≠ 0 := by
    intro h
    exact ellipticDiscriminant_ne_zero hj hu (by simp [ellipticDiscriminant, h])
  apply (div_eq_iff hd).mpr
  unfold coefficientA coefficientB
  ring

theorem cubic_no_repeated_root {j : k} (hj : j ≠ 0) (hu : j ≠ 1728) (x : k) :
    ¬ (cubic j x = 0 ∧ 3 * x ^ 2 + coefficientA j = 0) := by
  rintro ⟨hf, hd⟩
  have hA : coefficientA j = -3 * x ^ 2 := by linear_combination hd
  have hB : coefficientB j = 2 * x ^ 3 := by
    dsimp [cubic] at hf
    rw [hA] at hf
    linear_combination hf
  apply ellipticDiscriminant_ne_zero hj hu
  rw [ellipticDiscriminant, hA, hB]
  ring

theorem affine_jacobian_nonzero {j : k} (hj : j ≠ 0) (hu : j ≠ 1728)
    (x y : k) (h : y ^ 4 = cubic j x) :
    ¬ (3 * x ^ 2 + coefficientA j = 0 ∧ 4 * y ^ 3 = 0) := by
  rintro ⟨hx, hy⟩
  have hy0 : y = 0 := by
    have : y ^ 3 = 0 := (mul_eq_zero.mp hy).resolve_left (by norm_num)
    exact (pow_eq_zero_iff (by decide)).mp this
  exact cubic_no_repeated_root hj hu x ⟨by simpa [hy0] using h.symm, hx⟩

def legendreJ (l : k) : k := 256 * (1 - l + l ^ 2) ^ 3 / (l ^ 2 * (1 - l) ^ 2)

omit [CharZero k] in
theorem legendreJ_one_sub (l : k) : legendreJ (1 - l) = legendreJ l := by
  unfold legendreJ
  congr 1 <;> ring

theorem legendreJ_inv {l : k} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    legendreJ l⁻¹ = legendreJ l := by
  unfold legendreJ
  have h : 1 - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hi : 1 - l⁻¹ ≠ 0 := by
    intro he
    have hi1 : l⁻¹ = 1 := (sub_eq_zero.mp he).symm
    exact h1 (inv_eq_one.mp hi1)
  apply (div_eq_div_iff
    (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h0)) (pow_ne_zero 2 hi))
    (mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 h))).mpr
  field_simp [h0]
  ring

end Field
end ArithCoh.Parshin.IterationThirtySeven
