module

public import RequestProject.Jorgenson.Degeneration.SpinLogFrame
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric

/-! # The square-root metric on the actual plumbing neck

In the actual z chart, the squared norm of the spin frame is |z|/λ(log|z|).
Its square is exactly the inverse of the previously constructed hyperbolic
metric density. Pullback by z = exp(w), with the genuine half-frame multiplier,
gives squared frame norm 1/λ(Re w). No compactness of the neck is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Plumbing

/-- Squared norm of the constant square-root frame for dw. -/
def logFrameMetric (a s : ℝ) : ℝ := 1 / Collar.lam a s

/-- Squared norm of the square-root frame for dz on the actual annulus. -/
def neckFrameMetric (τ : Parameter) (z : ℂ) : ℝ :=
  ‖z‖ * logFrameMetric (Real.pi / τ.logLength) (Real.log ‖z‖)

theorem neck_lam_pos (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    0 < Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) := by
  have h := neck_log_mem τ hz
  apply Collar.lam_pos (div_pos Real.pi_pos τ.logLength_pos) h.2
  convert h.1 using 1 <;> field_simp

theorem neckFrameMetric_pos (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    0 < neckFrameMetric τ z :=
  mul_pos ((norm_nonneg τ.value).trans_lt hz.1) (one_div_pos.mpr (neck_lam_pos τ hz))

/-- Metric compatibility of the tensor-square identification with dz. -/
theorem neckFrameMetric_square (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    neckFrameMetric τ z ^ 2 * neckModelDensity τ z = 1 := by
  have hn := ((norm_nonneg τ.value).trans_lt hz.1).ne'
  have hl := (neck_lam_pos τ hz).ne'
  unfold neckFrameMetric logFrameMetric neckModelDensity modelDensity
  field_simp

/-- The tensor pairing preserves the induced Hermitian squared norms. -/
theorem square_pair_metric (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) (u v : ℂ) :
    (neckFrameMetric τ z * ‖u‖ ^ 2) * (neckFrameMetric τ z * ‖v‖ ^ 2) =
      ‖u * v‖ ^ 2 / neckModelDensity τ z := by
  have hd := (neckModelDensity_pos τ hz).ne'
  apply (eq_div_iff hd).mpr
  rw [norm_mul, mul_pow]
  linear_combination (‖u‖ ^ 2 * ‖v‖ ^ 2) * neckFrameMetric_square τ hz

theorem logHalfFrame_norm_square (w : ℂ) : ‖logHalfFrame w‖ ^ 2 = ‖Complex.exp w‖ := by
  rw [← norm_pow, logHalfFrame_square]

/-- Covariant pullback preserves the actual pointwise spin norm. -/
theorem logCoefficient_metric (τ : Parameter) (f : ℂ → ℂ) (w : ℂ) :
    logFrameMetric (Real.pi / τ.logLength) w.re * ‖logCoefficient f w‖ ^ 2 =
      neckFrameMetric τ (Complex.exp w) * ‖f (Complex.exp w)‖ ^ 2 := by
  have hlog : Real.log ‖Complex.exp w‖ = w.re := by
    rw [Complex.norm_exp, Real.log_exp]
  rw [logCoefficient, norm_mul, mul_pow, logHalfFrame_norm_square,
    neckFrameMetric, hlog]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
