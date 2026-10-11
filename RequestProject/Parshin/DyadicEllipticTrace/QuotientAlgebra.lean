import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicEllipticTrace

/-- Denominator-cleared minus quotient equation on the actual tower relations. -/
theorem minus_quotient_equation {R : Type*} [CommRing R] (a z y w : R)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) :
    (w+2*a*(1+z+z^2))^2 =
      (1+2*a^2)*(1+z)^4-4*(1+z)^2*y^2+2*y^4 := by
  have hy4 : y^4=(y^2)^2 := by ring
  rw [hy4, hy]
  linear_combination (1-2*a^2)*hw

theorem plus_quotient_equation {R : Type*} [CommRing R] (a z y w : R)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) :
    (w-2*a*(1-z+z^2))^2 =
      (1+2*a^2)*(1-z)^4+4*(1-z)^2*y^2+2*y^4 := by
  have hy4 : y^4=(y^2)^2 := by ring
  rw [hy4, hy]
  linear_combination (1-2*a^2)*hw

/-- Numerator of dt_minus under the derivation-frame formulas. -/
theorem minus_pullback_numerator {R : Type*} [CommRing R] (a z y w : R)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) :
    y*(4*y*w)-(1+z)*(2*w-4*a*z^3) =
      -2*(1-z)*(w+2*a*(1+z+z^2)) := by
  linear_combination 4*w*hy - 4*a*hw

theorem plus_pullback_numerator {R : Type*} [CommRing R] (a z y w : R)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) :
    -y*(4*y*w)-(1-z)*(2*w-4*a*z^3) =
      -2*(1+z)*(w-2*a*(1-z+z^2)) := by
  linear_combination -4*w*hy + 4*a*hw

def pullbackMatrix {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, -1; 2, 0, 0; 0, -1, -1]

theorem pullback_matrix_det {R : Type*} [CommRing R] :
    (pullbackMatrix (R := R)).det = 4 := by
  simp [pullbackMatrix, Matrix.det_fin_three]
  ring

def tau {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
def sigma {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, -1; 0, -1, 0; -1, 0, 0]

/-- Character calculation, before identification with actual generic traces. -/
theorem klein_trace_sum {R : Type*} [CommRing R] :
    (1+tau)+(1+sigma)+(1+tau*sigma) = (2 : R) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau, sigma] <;> ring

/-- Actual generic-field quotient coordinates, on the open where y is invertible. -/
theorem minus_quotient_coordinates {K : Type*} [Field K] (a z y w : K)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) (hne : y ≠ 0) :
    (-(w+2*a*(1+z+z^2))/y^2)^2 =
      (1+2*a^2)*((1+z)/y)^4-4*((1+z)/y)^2+2 := by
  field_simp [hne]
  linear_combination minus_quotient_equation a z y w hy hw

theorem plus_quotient_coordinates {K : Type*} [Field K] (a z y w : K)
    (hy : y^2=z-a*w) (hw : w^2=1+z^4) (hne : y ≠ 0) :
    ((w-2*a*(1-z+z^2))/y^2)^2 =
      (1+2*a^2)*((1-z)/y)^4+4*((1-z)/y)^2+2 := by
  field_simp [hne]
  linear_combination plus_quotient_equation a z y w hy hw

end ArithCoh.Parshin.DyadicEllipticTrace
