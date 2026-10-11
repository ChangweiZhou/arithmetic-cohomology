import RequestProject.Parshin.IterationThirtyFour.Reciprocal
import Mathlib.Algebra.Polynomial.Derivative
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFour
open Polynomial
variable {R : Type*} [CommRing R]

def weightedEquation (a s x y w : R) := a*w^2-(1-s)*x^2-s*(x^4+y^4+1)
def tailX (z u v : R) (k : ℕ) := z^2*(u^2+z^(4*(k+1))*v)
def tailEquation (a z u v : R) (k : ℕ) :=
  a*v^2-(1-z^4)*(u^2+z^(4*(k+1))*v)^2-
    z^8*(u^2+z^(4*(k+1))*v)^4-z^4*u^4-1

theorem tail_conic_identity (z u v : R) (k : ℕ) :
    tailX z u v k-(z*u)^2=z^(4*(k+1))*(z^2*v) := by
  unfold tailX
  ring

/-- Exact strict-transform equation after fourth-root base change, all indices. -/
theorem tail_equation_identity (a z u v : R) (k : ℕ) :
    weightedEquation a (z^4) (tailX z u v k) (z*u) (z^2*v)=
      z^4*tailEquation a z u v k := by
  unfold weightedEquation tailEquation tailX
  ring

theorem tail_central_equation (u v : R) (k : ℕ) :
    tailEquation 1 0 u v k=v^2-u^4-1 := by
  simp [tailEquation,show 4*(k+1)≠0 by omega]
  ring

theorem hierarchy_tail_central (u v : R) (j k : ℕ) :
    tailEquation (reciprocalN (0:R) j) 0 u v k=v^2-u^4-1 := by
  rw [reciprocalN_constant,tail_central_equation]

def overlapEquation (a y q r : R) (k : ℕ) :=
  a*r^2-(1-(y*q)^4)*(1+(y*q)^(4*(k+1))*r)^2-
    q^4*(y^8*(1+(y*q)^(4*(k+1))*r)^4+y^4+1)

theorem overlap_identity (a y q r : R) (k : ℕ) :
    weightedEquation a ((y*q)^4) (y^2*(1+(y*q)^(4*(k+1))*r)) y (y^2*r)=
      y^4*overlapEquation a y q r k := by
  unfold weightedEquation overlapEquation
  ring

theorem overlap_central_equation (r : R) (k : ℕ) :
    overlapEquation 1 0 0 r k=r^2-1 := by
  simp [overlapEquation,show 4*(k+1)≠0 by omega]

theorem overlap_actual_derivative (r : R) (k : ℕ) :
    (overlapEquation (1:R[X]) 0 0 X k).derivative.eval r=2*r := by
  rw [overlap_central_equation]
  simp [derivative_pow]

/-- Actual nonzero implicit derivative at either proposed node chart point.
This is not asserted to be an already-glued semistable surface. -/
theorem overlap_implicit_regular {K : Type*} [Field K] (h2 : (2:K)≠0) (k : ℕ) :
    (overlapEquation (1:K[X]) 0 0 X k).derivative.eval 1≠0 ∧
    (overlapEquation (1:K[X]) 0 0 X k).derivative.eval (-1)≠0 := by
  rw [overlap_actual_derivative,overlap_actual_derivative]
  constructor <;> simpa using h2

/-- Actual rational overlap of exceptional and bridge equations. -/
theorem tail_overlap_identity {K : Type*} [Field K] (a z u v : K) (k : ℕ)
    (hu : u≠0) :
    overlapEquation a (z*u) (1/u) (v/u^2) k=tailEquation a z u v k/u^4 := by
  have he : (z*u)*(1/u)=z := by field_simp
  unfold overlapEquation tailEquation
  rw [he]
  field_simp
  ring

theorem tail_infinity_equation {K : Type*} [Field K] (u v : K)
    (hu : u≠0) (he : v^2=u^4+1) :
    (v/u^2)^2=1+(1/u)^4 := by
  field_simp
  linear_combination he

/-- The limiting tail equation has no affine critical point in characteristic zero. -/
theorem tail_no_affine_critical {K : Type*} [Field K] [CharZero K]
    (u v : K) (h : v^2-u^4-1=0) : ¬(2*v=0 ∧ -4*u^3=0) := by
  rintro ⟨hv,hu⟩
  have hv0 : v=0 := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  have hu0 : u=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hu).resolve_left (by norm_num))
  simp [hv0,hu0] at h
end ArithCoh.Parshin.IterationThirtyFour
