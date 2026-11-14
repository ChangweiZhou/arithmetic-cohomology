module

public import RequestProject.Jorgenson.Degeneration.SpinChernConnection

/-! # The genuine unitary gauge for the logarithmic spin line

The positive gauge H^(-1/2) is an actual smooth real function. Its derivative
cancels the real radial part of ∂log H. Consequently the connection in this
unit frame is purely imaginary in the angular direction.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Scalar multiplying the holomorphic frame to give a unit frame. -/
def unitFrameScale (a s : ℝ) : ℝ :=
  Real.exp (-Real.log (logFrameMetric a s) / 2)

theorem unitFrameScale_pos (a s : ℝ) : 0 < unitFrameScale a s := Real.exp_pos _

theorem unitFrameScale_norm {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) :
    unitFrameScale a s ^ 2 * logFrameMetric a s = 1 := by
  have hp : 0 < logFrameMetric a s := one_div_pos.mpr (Collar.lam_pos ha hs hs')
  have he : unitFrameScale a s ^ 2 = Real.exp (-Real.log (logFrameMetric a s)) := by
    rw [unitFrameScale, sq, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']

theorem unitFrameScale_deriv {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) :
    HasDerivAt (unitFrameScale a) (-chernCoefficient a s * unitFrameScale a s) s := by
  have hp : 0 < logFrameMetric a s := one_div_pos.mpr (Collar.lam_pos ha hs hs')
  have hlog := (logFrameMetric_deriv ha.ne' s).log hp.ne'
  have hc := chernCoefficient_eq_metric_deriv ha hs hs'
  rw [hlog.deriv] at hc
  convert ((hlog.neg.div_const 2).exp) using 1
  change -chernCoefficient a s * unitFrameScale a s = _
  rw [hc]
  simp only [unitFrameScale, Pi.neg_apply]
  ring

/-- Gauge transform of the actual Chern one-form, evaluated on (u,v) in (s,φ). -/
def unitaryConnection (a s u v : ℝ) : ℂ :=
  ((deriv (unitFrameScale a) s / unitFrameScale a s * u : ℝ) : ℂ) +
    (chernCoefficient a s : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))

theorem unitaryConnection_eq {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) (u v : ℝ) :
    unitaryConnection a s u v = Complex.I * (chernCoefficient a s * v : ℝ) := by
  rw [unitaryConnection, (unitFrameScale_deriv ha hs hs').deriv]
  have he := (unitFrameScale_pos a s).ne'
  have h : -chernCoefficient a s * unitFrameScale a s / unitFrameScale a s =
      -chernCoefficient a s := mul_div_cancel_right₀ _ he
  rw [h]
  push_cast
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
