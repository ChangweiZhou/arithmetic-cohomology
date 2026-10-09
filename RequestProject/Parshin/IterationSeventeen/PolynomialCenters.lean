import RequestProject.Parshin.IterationFifteen.PatchBounds
import RequestProject.Parshin.HodgePatch.QuarticContraction
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch

def outerCenter : ℂ := Complex.I * (Real.sqrt 2 : ℂ)
def innerCenter : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

theorem sqrt_two_bounds : (7:ℝ)/5 < Real.sqrt 2 ∧ Real.sqrt 2 < 71/50 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2:ℝ)
  constructor <;> nlinarith

theorem outer_center_square : outerCenter^2 = -2 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [outerCenter,mul_pow,Complex.I_sq,h]

theorem outer_center_norm : ‖outerCenter‖ = Real.sqrt 2 := by
  simp [outerCenter,norm_mul,Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem inner_center_power : innerCenter^4 = -1 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h4 : (Real.sqrt 2 : ℂ)^4 = 4 := by
    calc _ = ((Real.sqrt 2 : ℂ)^2)^2 := by ring
         _ = 4 := by rw [h];norm_num
  have hz : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [sqrt_two_bounds.1]))
  unfold innerCenter
  rw [div_pow,h4]
  have hc : (1+Complex.I)^4 = (-4:ℂ) := by
    have hc2 : (1+Complex.I)^2 = 2*Complex.I := by
      ring_nf
      simp [Complex.I_sq]
    calc _ = ((1+Complex.I)^2)^2 := by ring
         _ = -4 := by rw [hc2,mul_pow,Complex.I_sq];norm_num
  rw [hc]
  norm_num

theorem inner_center_norm : ‖innerCenter‖ = 1 := by
  have h : ‖(1:ℂ)+Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
  have hz : Real.sqrt 2 ≠ 0 := ne_of_gt (by linarith [sqrt_two_bounds.1])
  simp [innerCenter,norm_div,h,Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg 2),hz]

def outerDerivative (e x z : ℂ) : ℂ :=
  2*x^2*z-e*x*(x+1)-2*e^2*x*z+4*e^4*z^3
def innerDerivative (e u z : ℂ) : ℂ :=
  4*z^3+2*u^2*z-e*u*(2*z+1)-e^2*u^2

theorem outer_hasDerivAt (e x z : ℂ) :
    HasDerivAt (outerEquation e x) (outerDerivative e x z) z := by
  convert ((((((hasDerivAt_id z).pow 2).const_mul (x^2)).add_const (x^4+1)).sub
    ((hasDerivAt_id z).const_mul (e*x*(x+1)))).sub
    (((hasDerivAt_id z).pow 2).const_mul (e^2*x))).add
    (((hasDerivAt_id z).pow 4).const_mul (e^4)) using 1 <;>
    first | (ext w;simp [outerEquation,outerDerivative];ring) |
      (simp [outerEquation,outerDerivative];ring)

theorem inner_hasDerivAt (e u z : ℂ) :
    HasDerivAt (innerEquation e u) (innerDerivative e u z) z := by
  convert ((((((hasDerivAt_id z).pow 4).add_const 1).add
    (((hasDerivAt_id z).pow 2).const_mul (u^2))).sub
    (((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const 1)).const_mul (e*u))).sub
    ((hasDerivAt_id z).const_mul (e^2*u^2))).add_const (e^4*u^4) using 1 <;>
    first | (ext w;simp [innerEquation,innerDerivative];ring) |
      (simp [innerEquation,innerDerivative];ring)

theorem outer_taylor (e x q w : ℂ) :
    outerEquation e x (q+w) =
      quarticEval (e^4) (4*e^4*q) (x^2-e^2*x+6*e^4*q^2)
        (outerDerivative e x q-2*q) (outerEquation e x q) w + (2*q)*w := by
  unfold outerEquation outerDerivative quarticEval
  ring

theorem inner_taylor (e u q w : ℂ) :
    innerEquation e u (q+w) =
      quarticEval 1 (4*q) (6*q^2+u^2-e*u)
        (innerDerivative e u q-4*q^3) (innerEquation e u q) w + (4*q^3)*w := by
  unfold innerEquation innerDerivative quarticEval
  ring

theorem outer_derivative_taylor (e x q w : ℂ) :
    outerDerivative e x (q+w) =
      quarticDerivative (e^4) (4*e^4*q) (x^2-e^2*x+6*e^4*q^2)
        (outerDerivative e x q-2*q) w + 2*q := by
  unfold outerDerivative quarticDerivative
  ring

theorem inner_derivative_taylor (e u q w : ℂ) :
    innerDerivative e u (q+w) =
      quarticDerivative 1 (4*q) (6*q^2+u^2-e*u)
        (innerDerivative e u q-4*q^3) w + 4*q^3 := by
  unfold innerDerivative quarticDerivative
  ring

theorem outer_derivative_actual (e x z : ℂ) (he : e ≠ 0) :
    outerDerivative e x z = e*IterationThirteen.smoothingDy (e⁻¹^2) x (e*z) 1 :=
  (outer_scaled_actual_gradient e x z he).symm

theorem inner_derivative_actual (e u z : ℂ) (he : e ≠ 0) :
    innerDerivative e u z = IterationThirteen.smoothingDy (e⁻¹^2) (e*u) z 1 := by
  rw [inner_actual_gradient e u z he]
  unfold innerDerivative
  ring

end ArithCoh.Parshin.IterationSeventeen
