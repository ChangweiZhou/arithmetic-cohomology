import RequestProject.Parshin.MovingQuartic.QuarticOverlap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic

/-! Exact characteristic-five Jacobian certificates on the X=1 chart.
The certificates are polynomial identities checked by Lean's kernel;
no Groebner computation or point census is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
variable {R : Type*} [CommRing R]

def movingHomogeneous (k x y z : R) : R :=
  k^2*y^2*(y^2-2*x*z)-
    (x^4+y^4+z^4+x^3*y+2*x*y*z^2+3*y*z^3+y^3*z+2*x^2*z^2)

def movingXSlice (k y z : R) : Polynomial R :=
  C (k^2*y^4)-C (2*k^2*z*y^2)*X-
    (X^4+C y*X^3+C (2*z^2)*X^2+C (2*y*z^2)*X+
      C (y^4+z^4+3*y*z^3+y^3*z))

theorem movingX_value (k x y z : R) :
    (movingXSlice k y z).eval x = movingHomogeneous k x y z := by
  simp [movingXSlice, movingHomogeneous]
  ring

theorem movingX_derivative_zero (k y z : R) :
    (movingXSlice k y z).derivative.eval 0 = -2*k^2*z*y^2-2*y*z^2 := by
  simp [movingXSlice, derivative_mul, derivative_pow]

def fiveChart (y z : R) : R :=
  4*y^2*(y^2-2*z)-1-y^4-z^4-y-2*y*z^2-3*y*z^3-y^3*z-2*z^2

theorem moving_five_chart {k : R} (hk : k^2=4) (y z : R) :
    movingHomogeneous k 1 y z = fiveChart y z := by
  unfold movingHomogeneous fiveChart
  rw [hk]
  ring

def fiveYSlice (z : R) : Polynomial R :=
  3*X^4-C z*X^3-C (8*z)*X^2-C (1+2*z^2+3*z^3)*X-C (1+z^4+2*z^2)

def fiveZSlice (y : R) : Polynomial R :=
  -X^4-C (3*y)*X^3-C (2*y+2)*X^2-C (8*y^2+y^3)*X+C (3*y^4-1-y)

theorem fiveY_value (y z : R) : (fiveYSlice z).eval y = fiveChart y z := by
  simp [fiveYSlice, fiveChart]; ring

theorem fiveZ_value (y z : R) : (fiveZSlice y).eval z = fiveChart y z := by
  simp [fiveZSlice, fiveChart]; ring

theorem fiveY_derivative (y z : R) :
    (fiveYSlice z).derivative.eval y = 12*y^3-3*y^2*z-16*y*z-1-2*z^2-3*z^3 := by
  simp [fiveYSlice, derivative_mul, derivative_pow]; ring

theorem fiveZ_derivative (y z : R) :
    (fiveZSlice y).derivative.eval z = -4*z^3-9*y*z^2-4*y*z-4*z-8*y^2-y^3 := by
  simp [fiveZSlice, derivative_mul, derivative_pow]; ring

theorem five_relationY (y z : R) :
    (y^2 + 2*y*z + 2*y + 4*z^3 + 4*z^2 + 1)*fiveChart y z +
    (y^3 + y^2*z + 2*y^2 + 4*y*z^3 + 2*y*z^2 + 2*y*z + y + 4*z^3 + 2*z^2 + z + 1)*(fiveYSlice z).derivative.eval y +
    (4*y^2*z + y*z^2 + 4*z^4 + z^3 + 3*z^2)*(fiveZSlice y).derivative.eval z - (y - z - 2) =
    5*(3*y^6 + 2*y^5*z + 6*y^5 + 12*y^4*z^3 + 6*y^4*z^2 - 8*y^4*z + 3*y^4 - 4*y^3*z^4 - y^3*z^3 - 9*y^3*z^2 - 8*y^3*z + 2*y^3 - 35*y^2*z^4 - 20*y^2*z^3 - 17*y^2*z^2 - 6*y^2*z - y^2 - 12*y*z^6 - 13*y*z^5 - 23*y*z^4 - 14*y*z^3 - 6*y*z^2 - 4*y*z - y - 4*z^7 - 4*z^6 - 10*z^5 - 4*z^4 - 5*z^3 - 2*z^2) := by
  rw [fiveY_derivative, fiveZ_derivative]
  unfold fiveChart
  ring

theorem five_relationZ (y z : R) :
    (2*y^2 + y*z + y + 4*z^3 + z + 3)*fiveChart y z +
    (2*y^3 + 2*y^2 + 4*y*z^3 + 3*y*z^2 + y*z + y + 4*z^3 + 4*z^2 + 2*z + 2)*(fiveYSlice z).derivative.eval y +
    (2*y^2 + 4*z^4 + 2*z^3)*(fiveZSlice y).derivative.eval z - (z^2 + 2*z) =
    5*(6*y^6 - y^5*z + 5*y^5 + 12*y^4*z^3 + 7*y^4*z^2 - 8*y^4*z + y^4 - 4*y^3*z^4 + 5*y^3*z^3 + 2*y^3*z^2 - 6*y^3*z + 4*y^3 - 29*y^2*z^4 - 19*y^2*z^3 - 8*y^2*z^2 - 11*y^2*z - y^2 - 12*y*z^6 - 12*y*z^5 - 17*y*z^4 - 18*y*z^3 - 9*y*z^2 - 7*y*z - y - 4*z^7 - 4*z^6 - 9*z^5 - 5*z^4 - 4*z^3 - 3*z^2 - z - 1) := by
  rw [fiveY_derivative, fiveZ_derivative]
  unfold fiveChart
  ring

variable {K : Type*} [Field K] [CharP K 5]

/-- The missing projective locus X=0 cannot contain a Jacobian zero.
Together with the X=1 classification this excludes additional geometric
singularities, without a finite-field point census. -/
theorem five_x_zero_no_jacobian {k y z : K} (hk : k^2=4)
    (hne : y≠0 ∨ z≠0) (hf : movingHomogeneous k 0 y z=0) :
    (movingXSlice k y z).derivative.eval 0 ≠ 0 := by
  have h3 : (3 : K)≠0 := (CharP.cast_eq_zero_iff K 5 3).not.mpr (by norm_num)
  have h2 : (2 : K)≠0 := (CharP.cast_eq_zero_iff K 5 2).not.mpr (by norm_num)
  have h57 : (57 : K)≠0 := (CharP.cast_eq_zero_iff K 5 57).not.mpr (by norm_num)
  have hy : y≠0 := by
    intro hy
    subst y
    have hz : z=0 := by
      simpa [movingHomogeneous] using hf
    exact hne.elim (fun h => h rfl) (fun h => h hz)
  have hz : z≠0 := by
    intro hz
    subst z
    have hh : (3 : K)*y^4=0 := by
      unfold movingHomogeneous at hf
      linear_combination hf-y^4*hk
    exact mul_ne_zero h3 (pow_ne_zero 4 hy) hh
  intro hd
  rw [movingX_derivative_zero, hk] at hd
  have hh : (-2*y*z)*(4*y+z)=0 := by linear_combination hd
  have ht : 4*y+z=0 := (mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2) hy) hz)
  have he : z= -4*y := by linear_combination ht
  rw [he] at hf
  unfold movingHomogeneous at hf
  have hzero : (57 : K)*y^4=0 := by linear_combination -hf+y^4*hk
  exact mul_ne_zero h57 (pow_ne_zero 4 hy) hzero

def fiveChartSingular (y z : K) : Prop :=
  fiveChart y z=0 ∧ (fiveYSlice z).derivative.eval y=0 ∧
    (fiveZSlice y).derivative.eval z=0

/-- Classification over every characteristic-five field, hence including
geometric points, rather than just the five rational residue points. -/
theorem fiveChartSingular_iff (y z : K) :
    fiveChartSingular y z ↔ (y=2 ∧ z=0) ∨ (y=0 ∧ z= -2) := by
  have h5 : (5 : K)=0 := CharP.cast_eq_zero K 5
  constructor
  · rintro ⟨hf, hy, hz⟩
    have h1 := five_relationY y z
    have h2 := five_relationZ y z
    rw [hf, hy, hz, h5] at h1 h2
    have hyz : y-z-2=0 := by linear_combination -h1
    have hzz : z*(z+2)=0 := by linear_combination -h2
    rcases mul_eq_zero.mp hzz with hz | hz
    · exact Or.inl ⟨by linear_combination hyz+hz, hz⟩
    · have hz' : z= -2 := by linear_combination hz
      exact Or.inr ⟨by linear_combination hyz+hz, hz'⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    all_goals
      rw [fiveChartSingular, fiveY_derivative, fiveZ_derivative]
      unfold fiveChart
    · refine ⟨?_, ?_, ?_⟩
      · linear_combination 9*h5
      · linear_combination 19*h5
      · linear_combination -8*h5
    · refine ⟨?_, ?_, ?_⟩
      · linear_combination -5*h5
      · linear_combination 3*h5
      · linear_combination 8*h5

def fiveMixedSlice (y : K) : Polynomial K :=
  C (12*y^3-1)-C (3*y^2+16*y)*X-2*X^2-3*X^3

def fiveChartHessian (y z : K) : K :=
  (fiveYSlice z).derivative.derivative.eval y*
    (fiveZSlice y).derivative.derivative.eval z -
    ((fiveMixedSlice y).derivative.eval z)^2

theorem five_Hessians :
    fiveChartHessian (2 : K) 0=1 ∧ fiveChartHessian (0 : K) (-2)=2 := by
  have h5 : (5 : K)=0 := CharP.cast_eq_zero K 5
  constructor
  all_goals
    simp [fiveChartHessian, fiveYSlice, fiveZSlice, fiveMixedSlice,
      derivative_sub, derivative_add, derivative_neg, derivative_mul, derivative_pow,
      derivative_C, derivative_X, eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_X]
  · linear_combination -733*h5
  · linear_combination -490*h5

theorem five_singular_Hessian_ne_zero {y z : K} (h : fiveChartSingular y z) :
    fiveChartHessian y z ≠ 0 := by
  rcases (fiveChartSingular_iff y z).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [five_Hessians.1]
    exact one_ne_zero
  · rw [five_Hessians.2]
    exact (CharP.cast_eq_zero_iff K 5 2).not.mpr (by norm_num)

def movingParameterSlice (x y z : K) : Polynomial K :=
  C (y^2*(y^2-2*x*z))*X^2-
    C (x^4+y^4+z^4+x^3*y+2*x*y*z^2+3*y*z^3+y^3*z+2*x^2*z^2)

theorem movingParameter_value (k x y z : K) :
    (movingParameterSlice x y z).eval k = movingHomogeneous k x y z := by
  simp [movingParameterSlice, movingHomogeneous]
  ring

theorem movingParameter_derivative (k x y z : K) :
    (movingParameterSlice x y z).derivative.eval k = 2*k*y^2*(y^2-2*x*z) := by
  simp [movingParameterSlice, derivative_mul, derivative_pow]
  ring

/-- The parameter derivative is a unit at the previously missed infinity
point and zero at the finite point. No critical trajectory is presumed. -/
theorem five_parameter_responses :
    (movingParameterSlice (1 : K) 2 0).derivative.eval 2=4 ∧
    (movingParameterSlice (1 : K) 0 (-2)).derivative.eval 2=0 := by
  have h5 : (5 : K)=0 := CharP.cast_eq_zero K 5
  rw [movingParameter_derivative, movingParameter_derivative]
  constructor
  · linear_combination 12*h5
  · ring

theorem five_infinity_parameter_unit :
    IsUnit ((movingParameterSlice (1 : K) 2 0).derivative.eval 2) := by
  rw [five_parameter_responses.1]
  exact isUnit_iff_ne_zero.mpr ((CharP.cast_eq_zero_iff K 5 4).not.mpr (by norm_num))

end ArithCoh.Parshin.MovingQuartic
