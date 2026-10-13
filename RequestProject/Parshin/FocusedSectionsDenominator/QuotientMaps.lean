import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Quotients
variable {K : Type*} [Field K] [CharZero K]
def H (z : K) := -3*z*(z^2-48)*(z^2+144)*(z^2+16)
def rx1 (z : K) := -48*z/(z^2-48)
def gy1 (z : K) := 12/(z^2-48)^2
def rx2 (z : K) := -3072*z^3/((z^2-48)*(z^2+48)^2)
def gy2 (z : K) := -96*z*(z^4-32*z^2+2304)/((z^2-48)^2*(z^2+48)^3)
def rx3 (z : K) := -z*(z^2+144)/(3*(z^2+16))
def gy3 (z : K) := (z^2-48)/(9*(z^2+16)^2)

theorem first_map_equation (z Y : K) (hz : z^2-48 ≠ 0) (hY : Y^2=H z) :
    (gy1 z*Y)^2=(rx1 z)^3+9*rx1 z := by
  simp only [mul_pow, hY]
  unfold gy1 rx1 H
  field_simp
  ring

theorem second_map_equation (z Y : K) (hz : z^2-48 ≠ 0) (hp : z^2+48 ≠ 0)
    (hY : Y^2=H z) : (gy2 z*Y)^2=(rx2 z)^3+9*rx2 z := by
  simp only [mul_pow, hY]
  unfold gy2 rx2 H
  field_simp
  ring

theorem third_map_equation (z Y : K) (hz : z^2+16 ≠ 0) (hY : Y^2=H z) :
    (gy3 z*Y)^2=(rx3 z)^3-48*rx3 z := by
  simp only [mul_pow, hY]
  unfold gy3 rx3 H
  field_simp
  ring

/-- Numerator of dx from the quotient rule for the first rational x-map. -/
def dx1 (z : K) := 48*(z^2+48)/(z^2-48)^2
def dx2 (z : K) := 3072*z^2*(3*z^4-96*z^2+6912)/((z^2-48)^2*(z^2+48)^3)
def dx3 (z : K) := -(z^2-48)^2/(3*(z^2+16)^2)

theorem first_differential (z : K) : dx1 z=2*gy1 z*(2*(z^2+48)) := by
  unfold dx1 gy1
  ring

theorem second_differential (z : K) : dx2 z=2*gy2 z*(-48*z) := by
  unfold dx2 gy2
  ring

theorem third_differential (z : K) (hz : z^2+16 ≠ 0) : dx3 z=2*gy3 z*(-3/2*(z^2-48)) := by
  unfold dx3 gy3
  field_simp
  ring

def differentialMatrix : Matrix (Fin 3) (Fin 3) ℚ := !![96,0,2;0,-48,0;72,0,-3/2]
theorem differential_determinant : differentialMatrix.det=13824 := by
  norm_num [differentialMatrix, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

theorem differential_matrix_invertible : IsUnit differentialMatrix.det := by
  rw [differential_determinant]
  norm_num

/-- Linear independence of the ACTUAL polynomial coefficient vectors. -/
theorem differential_coefficients_independent (a b c : K)
    (h0 : 96*a+72*c=0) (h1 : -48*b=0) (h2 : 2*a-3*c/2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  constructor
  · linear_combination (1/192 : K)*h0+(1/4 : K)*h2
  constructor
  · linear_combination (-1/48 : K)*h1
  · linear_combination (1/144 : K)*h0-(1/3 : K)*h2
end ArithCoh.Parshin.FocusedSectionsDenominator.Quotients
