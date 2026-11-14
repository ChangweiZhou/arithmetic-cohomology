module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusRadialMass
public import RequestProject.Jorgenson.Degeneration.SpinLogDbarPullback

/-! Literal annulus dbar model energy, with its actual logarithmic Jacobian
and half-mode differential. This is the unscaled coefficient form norm. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing Cylinder ArithCoh.Archimedean

theorem annulusModeTest_dbar_norm_square (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) {z : ℂ} (hz : z ≠ 0) :
    4 * (‖localDbar (annulusModeTest τ n v) z‖ ^ 2 * ‖z‖ ^ 3) =
      ‖deriv (v : ℝ → ℂ) (Real.log ‖z‖) -
        (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log ‖z‖)‖ ^ 2 := by
  have hf : logCoefficient (annulusModeTest τ n v) = complexModeCoefficient n v := by
    funext w
    exact annulusModeTest_logPullback τ n v w
  have hp := logCoefficient_localDbar (annulusModeTest τ n v) (Complex.log z)
    ((annulusModeTest τ n v).contDiff.differentiable (by simp) _)
  rw [hf] at hp
  have he := localDbar_complexMode_norm n v (Complex.log z)
    (deriv (v : ℝ → ℂ) (Real.log ‖z‖))
    (by simpa only [Complex.log_re] using
      (v.contDiff.differentiable (by simp) (Real.log ‖z‖)).hasDerivAt)
  rw [hp] at he
  simp only [norm_mul,mul_pow,norm_star,logHalfFrame_norm_square,Complex.exp_log hz,Complex.log_re] at he
  nlinarith [he]

theorem annulusModeTest_dbar_model_density (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) {z : ℂ} (hz : z ≠ 0) :
    neckFrameMetric τ z * Complex.normSq (localDbar (annulusModeTest τ n v) z) =
      ‖deriv (v : ℝ → ℂ) (Real.log ‖z‖) -
        (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log ‖z‖)‖ ^ 2 /
        (4 * Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) * ‖z‖ ^ 2) := by
  have hn := annulusModeTest_dbar_norm_square τ n v hz
  generalize hN : ‖deriv (v : ℝ → ℂ) (Real.log ‖z‖) -
    (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log ‖z‖)‖ ^ 2 = N at hn ⊢
  rw [Complex.normSq_eq_norm_sq]
  unfold neckFrameMetric logFrameMetric
  by_cases hl : Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) = 0
  · simp [hl]
  · have h0 := norm_ne_zero_iff.mpr hz
    field_simp
    nlinarith [hn]

end ArithCoh.Jorgenson.Degeneration.Spin
