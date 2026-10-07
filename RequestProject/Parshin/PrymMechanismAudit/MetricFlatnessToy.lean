import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymMechanismAudit

/-- Positive scalar metric toy on a trivial complex line in real coordinates.
This is not a Quillen metric producer or a construction of a Chern form. -/
def planeLogMetric (x y : ℝ) : ℝ := -(x^2+y^2)

def planeMetric (x y : ℝ) : ℝ := Real.exp (planeLogMetric x y)

theorem plane_metric_pos (x y : ℝ) : 0<planeMetric x y := Real.exp_pos _

theorem plane_metric_log (x y : ℝ) : Real.log (planeMetric x y)=planeLogMetric x y := by
  exact Real.log_exp _

theorem plane_first_x (x y : ℝ) : deriv (fun u => planeLogMetric u y) x = -2*x := by
  simp [planeLogMetric]

theorem plane_first_y (x y : ℝ) : deriv (fun v => planeLogMetric x v) y = -2*y := by
  simp [planeLogMetric]

theorem plane_second_x (x y : ℝ) : deriv (deriv (fun u => planeLogMetric u y)) x = -2 := by
  have hf : deriv (fun u => planeLogMetric u y) = fun u : ℝ => -2*u :=
    funext (fun u => plane_first_x u y)
  rw [hf]
  simpa using ((hasDerivAt_id x).const_mul (-2)).deriv

theorem plane_second_y (x y : ℝ) : deriv (deriv (fun v => planeLogMetric x v)) y = -2 := by
  have hf : deriv (fun v => planeLogMetric x v) = fun v : ℝ => -2*v :=
    funext (fun v => plane_first_y x v)
  rw [hf]
  simpa using ((hasDerivAt_id y).const_mul (-2)).deriv

theorem plane_coordinate_laplacian (x y : ℝ) :
    deriv (deriv (fun u => planeLogMetric u y)) x+
      deriv (deriv (fun v => planeLogMetric x v)) y = -4 := by
  rw [plane_second_x, plane_second_y]
  norm_num

theorem positive_metric_nonzero_log_laplacian (x y : ℝ) :
    0<planeMetric x y ∧ deriv (deriv (fun u => Real.log (planeMetric u y))) x+
      deriv (deriv (fun v => Real.log (planeMetric x v))) y ≠ 0 := by
  simp_rw [plane_metric_log]
  exact ⟨plane_metric_pos x y, by rw [plane_coordinate_laplacian]; norm_num⟩

end ArithCoh.Parshin.PrymMechanismAudit
