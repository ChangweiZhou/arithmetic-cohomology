import RequestProject.Parshin.IterationFourteen.PadicSpecialization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen
open IterationThirteen
variable {R : Type*} [CommRing R]

def parameterQ (t : R) : R := 16*t^2+88*t+125
def parameterA (t : R) : R := 2048*t^4-9728*t^3+2880*t^2+30456*t-30375
/-- Proposed normalized plane discriminant. Equality with the actual
Macaulay resultant and stable boundary section is not part of this definition. -/
def discriminantCandidate (t : R) : R := 4*t*(t+2)*parameterQ t*parameterA t^2

def symmetricEquation (t s p : R) : R := s^4+1-(4*s^2+s+1)*p+(t+2)*p^2

theorem symmetric_coordinates (t x y : R) :
    smoothing t x y 1=symmetricEquation t (x+y) (x*y) := by
  unfold smoothing node symmetricEquation
  ring

theorem diagonal_equation (t r : R) :
    smoothing t r r 1=(t+2)*r^4-2*r^3-r^2+1 := by
  unfold smoothing node
  ring

theorem parameter_direction_actual (x y : R) :
    (Polynomial.derivative (smoothing Polynomial.X (Polynomial.C x)
      (Polynomial.C y) 1)).eval 0=x^2*y^2 := by
  unfold smoothing node
  simp [Polynomial.derivative_pow]

theorem off_diagonal_gradient_difference (t x y : R) :
    smoothingDx t x y 1-smoothingDy t x y 1=
      (x-y)*(4*(x^2+x*y+y^2)+x+y+1-2*t*x*y) := by
  unfold smoothingDx smoothingDy nodeDx nodeDy
  ring

theorem diagonal_hessian_parameter {K : Type*} [Field K] [CharZero K]
    (r : K) (hr : r≠0) :
    IterationFourteen.smoothingHessianDet ((3*r+1-4*r^2)/(2*r^2)) r r=
      r*(3*r+2)*(16*r-1) := by
  unfold IterationFourteen.smoothingHessianDet IterationFourteen.smoothingHxx
    IterationFourteen.smoothingHxy IterationFourteen.smoothingHyy
  field_simp
  ring

theorem candidate_at_seven :
    discriminantCandidate (7:ℤ)=2^2*3^6*5^2*7*61^3*3469^2 := by decide

theorem q_at_seven : parameterQ (7:ℤ)=61*25 := by decide
theorem a_at_seven : parameterA (7:ℤ)=61*3^2*3469 := by decide

theorem parameterQ_lower {t : ℝ} (ht : 0≤t) : 16*t^2≤parameterQ t := by
  unfold parameterQ
  linarith

theorem parameterA_lower {t : ℝ} (ht : 10≤t) : 1024*t^4≤parameterA t := by
  have hp : 0≤(1024*t-9728)*t^3 := mul_nonneg (by linarith) (by positivity)
  unfold parameterA
  nlinarith [sq_nonneg t]

theorem candidate_growth {t : ℝ} (ht : 10≤t) :
    (2:ℝ)^26*t^12≤discriminantCandidate t := by
  have hQ := parameterQ_lower (by linarith : 0≤t)
  have hA := parameterA_lower ht
  have ht0 : 0≤t := by linarith
  have hQ0 : 0≤parameterQ t := le_trans (by positivity) hQ
  have hA0 : 0≤parameterA t := le_trans (by positivity) hA
  unfold discriminantCandidate
  calc
    _ = 4*t*t*(16*t^2)*(1024*t^4)^2 := by ring
    _ ≤ 4*t*(t+2)*parameterQ t*(parameterA t)^2 := by gcongr <;> linarith

theorem log_candidate_growth {t : ℝ} (ht : 10≤t) :
    26*Real.log 2+12*Real.log t≤Real.log (discriminantCandidate t) := by
  have ht0 : 0<t := by linarith
  have hl := Real.log_le_log (by positivity : 0<(2:ℝ)^26*t^12) (candidate_growth ht)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  exact hl

end ArithCoh.Parshin.IterationFifteen
