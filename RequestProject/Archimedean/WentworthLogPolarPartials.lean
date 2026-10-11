module

public import RequestProject.Archimedean.WentworthLogPolarDifferential

set_option autoImplicit false

/-!
# Actual partial-derivative rules for logarithmic polar coordinates

The product, sum and sign rules below act on the literal Fréchet partials.
The two coordinate functions and their four partial derivatives are computed
from the previously proved pullback chain rule.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

theorem dx_add {u v : Plane → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    dx (fun q => u q + v q) p = dx u p + dx v p := by
  unfold dx
  rw [fderiv_fun_add (hu p) (hv p), ContinuousLinearMap.add_apply]

theorem dy_add {u v : Plane → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    dy (fun q => u q + v q) p = dy u p + dy v p := by
  unfold dy
  rw [fderiv_fun_add (hu p) (hv p), ContinuousLinearMap.add_apply]

theorem dx_mul {u v : Plane → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    dx (fun q => u q * v q) p = dx u p * v p + u p * dx v p := by
  unfold dx
  rw [fderiv_fun_mul (hu p) (hv p)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dy_mul {u v : Plane → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (p : Plane) :
    dy (fun q => u q * v q) p = dy u p * v p + u p * dy v p := by
  unfold dy
  rw [fderiv_fun_mul (hu p) (hv p)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dy_neg (u : Plane → ℝ) (p : Plane) : dy (fun q => -u q) p = -dy u p := by
  unfold dy
  rw [fderiv_fun_neg, ContinuousLinearMap.neg_apply]

def logX (p : Plane) : ℝ := (logPolar p).1
def logY (p : Plane) : ℝ := (logPolar p).2

theorem differentiable_logX : Differentiable ℝ logX :=
  (contDiff_logPolar 1).fst.differentiable (by norm_num)

theorem differentiable_logY : Differentiable ℝ logY :=
  (contDiff_logPolar 1).snd.differentiable (by norm_num)

@[simp] theorem dx_logX (p : Plane) : dx logX p = logX p := by
  change dx (logPullback Prod.fst) p = logX p
  rw [dx_logPullback differentiable_fst]
  simp [dx, dy, fderiv_fst, logX, logPolar]

@[simp] theorem dx_logY (p : Plane) : dx logY p = logY p := by
  change dx (logPullback Prod.snd) p = logY p
  rw [dx_logPullback differentiable_snd]
  simp [dx, dy, fderiv_snd, logY, logPolar]

@[simp] theorem dy_logX (p : Plane) : dy logX p = -logY p := by
  change dy (logPullback Prod.fst) p = -logY p
  rw [dy_logPullback differentiable_fst]
  simp [dx, dy, fderiv_fst, logY, logPolar]

@[simp] theorem dy_logY (p : Plane) : dy logY p = logX p := by
  change dy (logPullback Prod.snd) p = logX p
  rw [dy_logPullback differentiable_snd]
  simp [dx, dy, fderiv_snd, logX, logPolar]

/-- Chain rule written using the two actual coordinate functions. -/
theorem dx_logPullback_cartesian {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dx (logPullback u) p = logX p * logPullback (dx u) p + logY p * logPullback (dy u) p := by
  rw [dx_logPullback hu]
  unfold logX logY logPullback logPolar
  ring

theorem dy_logPullback_cartesian {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dy (logPullback u) p = -logY p * logPullback (dx u) p + logX p * logPullback (dy u) p := by
  rw [dy_logPullback hu]
  unfold logX logY logPullback logPolar
  ring

end ArithCoh.Archimedean.WentworthCollar

end
