module

public import RequestProject.Jorgenson.Degeneration.SpinNeckMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The Chern coefficient of the actual logarithmic spin metric

For the holomorphic square-root frame for dw, H(s)=1/λ(s) is its
Hermitian squared norm. The coefficient of its Chern connection is
∂ log H = (H′/(2H)) dw. We compute this coefficient and its derivative
from actual real derivatives of the metric, including the hyperbolic
curvature identity. The spinor Laplacian is not defined in this file.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The spin metric is a sine function on the logarithmic strip. -/
theorem logFrameMetric_eq_sine (a s : ℝ) :
    logFrameMetric a s = Real.sin (-a * s) / a := by
  simp [logFrameMetric, Collar.lam, div_eq_mul_inv, mul_comm]

/-- Genuine derivative of the Hermitian squared norm. -/
theorem logFrameMetric_deriv {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (logFrameMetric a) (-Real.cos (-a * s)) s := by
  have h := (((hasDerivAt_id s).const_mul (-a)).sin).div_const a
  convert h using 1
  · funext t
    exact logFrameMetric_eq_sine a t
  · simp only [id_eq, mul_one]
    field_simp

/-- Coefficient of ∂log H in the holomorphic logarithmic square-root frame. -/
def chernCoefficient (a s : ℝ) : ℝ :=
  -a * Real.cos (-a * s) / (2 * Real.sin (-a * s))

/-- The displayed coefficient is derived from the actual metric, not a supplied connection. -/
theorem chernCoefficient_eq_metric_deriv {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) :
    chernCoefficient a s = deriv (fun t => Real.log (logFrameMetric a t)) s / 2 := by
  have hp := Collar.lam_pos ha hs hs'
  have hH : logFrameMetric a s ≠ 0 := (one_div_pos.mpr hp).ne'
  rw [((logFrameMetric_deriv ha.ne' s).log hH).deriv,
    logFrameMetric_eq_sine]
  unfold chernCoefficient
  field_simp

/-- Metric compatibility in the holomorphic frame. -/
theorem chernCoefficient_metric_compatibility {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) :
    deriv (logFrameMetric a) s = 2 * chernCoefficient a s * logFrameMetric a s := by
  have hp := Collar.lam_pos ha hs hs'
  have hn : Real.sin (-a * s) ≠ 0 := by
    intro h
    unfold Collar.lam at hp
    rw [h] at hp
    norm_num at hp
  rw [(logFrameMetric_deriv ha.ne' s).deriv, logFrameMetric_eq_sine]
  unfold chernCoefficient
  simp only [neg_mul] at hn ⊢
  field_simp

/-- Curvature coefficient: the spin connection has half the canonical curvature. -/
theorem chernCoefficient_deriv {a s : ℝ} (ha : 0 < a)
    (hs : s < 0) (hs' : -Real.pi / a < s) :
    HasDerivAt (chernCoefficient a) (-(Collar.lam a s ^ 2) / 2) s := by
  have hp := Collar.lam_pos ha hs hs'
  have hn : Real.sin (-a * s) ≠ 0 := by
    intro h
    unfold Collar.lam at hp
    rw [h] at hp
    norm_num at hp
  have hcos := (((hasDerivAt_id s).const_mul (-a)).cos).const_mul (-a)
  have hsin := (((hasDerivAt_id s).const_mul (-a)).sin).const_mul 2
  simp only [id_eq, mul_one] at hcos hsin
  convert hcos.div hsin (mul_ne_zero (by norm_num) hn) using 1
  unfold Collar.lam
  simp only [neg_mul] at hn ⊢
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (-(a * s))]

end ArithCoh.Jorgenson.Degeneration.Spin
