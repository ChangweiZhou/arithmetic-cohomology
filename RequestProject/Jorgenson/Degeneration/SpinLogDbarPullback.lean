module
public import RequestProject.Jorgenson.Degeneration.SpinLogFrame
public import RequestProject.Archimedean.ChartFrameDbarCovariance

/-! Exact anti-holomorphic derivative pullback in the actual logarithmic spin
half-frame, including the genuine conjugate tangent-coordinate Jacobian. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem logCoefficient_localDbar (f : ℂ → ℂ) (w : ℂ)
    (hf : DifferentiableAt ℝ f (Complex.exp w)) :
    localDbar (logCoefficient f) w =
      logHalfFrame w * localDbar f (Complex.exp w) * star (Complex.exp w) := by
  have hh : logCoefficient f = (fun z => logHalfFrame z * f (Complex.exp z)) := by
    funext z
    exact mul_comm _ _
  rw [hh]
  exact localDbar_mul_comp_of_hasDerivAt hf (Complex.hasDerivAt_exp w)
    (logHalfFrame_holomorphic w).hasDerivAt

end ArithCoh.Jorgenson.Degeneration.Spin
