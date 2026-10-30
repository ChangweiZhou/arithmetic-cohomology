module
public import RequestProject.Jorgenson.Degeneration.SpinLogWeightedCoefficient
public import RequestProject.Jorgenson.Degeneration.SpinNeckMetric

/-! The transformed complex coefficients are the ORIGINAL real neck metric
and hyperbolic density, rather than independently chosen model weights. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing

theorem logSpinMetric_neck (τ : Parameter) (w : ℂ) :
    logSpinMetricCoefficient (fun z => (neckFrameMetric τ z : ℂ)) w =
      (logFrameMetric (Real.pi / τ.logLength) w.re : ℂ) := by
  have hb : logHalfFrame w * star (logHalfFrame w) = (‖Complex.exp w‖ : ℂ) := by
    simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      logHalfFrame_norm_square]
  unfold logSpinMetricCoefficient neckFrameMetric
  dsimp only
  rw [hb, Complex.norm_exp, Real.log_exp]
  push_cast
  field_simp [Real.exp_ne_zero]

theorem logArea_neck (τ : Parameter) (w : ℂ) :
    logAreaCoefficient (fun z => (neckModelDensity τ z : ℂ)) w =
      (modelDensity τ w.re : ℂ) := by
  unfold logAreaCoefficient neckModelDensity
  have hz : Complex.exp w * star (Complex.exp w) = (‖Complex.exp w‖ ^ 2 : ℝ) := by
    simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  dsimp only
  rw [mul_assoc, hz]
  rw [Complex.norm_exp, Real.log_exp]
  push_cast
  field_simp [Real.exp_ne_zero]
end ArithCoh.Jorgenson.Degeneration.Spin
