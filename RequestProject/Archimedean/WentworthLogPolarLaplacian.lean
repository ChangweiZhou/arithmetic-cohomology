module

public import RequestProject.Archimedean.WentworthLogPolarPartials
public import RequestProject.Archimedean.WentworthLogPolarEnergy

set_option autoImplicit false

/-!
# Actual Laplacian transformation to logarithmic polar coordinates

The cancellation of the first-order and mixed terms is proved by applying
the actual derivative product/chain rules twice. Cartesian harmonicity
therefore produces the literal harmonicity premise of the checked collar
Green identity, with no supplied coordinate-PDE identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- The real coordinate Laplacian transforms by the same exp(2t) factor as energy. -/
theorem laplace_logPullback {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    laplace (logPullback u) p = Real.exp (2 * p.1) * laplace u (logPolar p) := by
  have hdu := hu.differentiable (by norm_num)
  have hdx := (contDiff_dx hu).differentiable (by norm_num)
  have hdy := (contDiff_dy hu).differentiable (by norm_num)
  have hf := differentiable_logPullback hdx
  have hg := differentiable_logPullback hdy
  have hx := differentiable_logX
  have hy := differentiable_logY
  have hF : dx (logPullback u) = fun q =>
      logX q * logPullback (dx u) q + logY q * logPullback (dy u) q :=
    funext (dx_logPullback_cartesian hdu)
  have hG : dy (logPullback u) = fun q =>
      -logY q * logPullback (dx u) q + logX q * logPullback (dy u) q :=
    funext (dy_logPullback_cartesian hdu)
  change dx (dx (logPullback u)) p + dy (dy (logPullback u)) p = _
  rw [hF, hG, dx_add (hx.fun_mul hf) (hy.fun_mul hg),
    dy_add (hy.fun_neg.fun_mul hf) (hx.fun_mul hg)]
  rw [dx_mul hx hf, dx_mul hy hg, dy_mul hy.fun_neg hf, dy_mul hx hg, dy_neg]
  rw [dx_logX, dx_logY, dy_logX, dy_logY]
  rw [dx_logPullback_cartesian hdx, dx_logPullback_cartesian hdy,
    dy_logPullback_cartesian hdx, dy_logPullback_cartesian hdy]
  calc
    _ = (logX p ^ 2 + logY p ^ 2) * laplace u (logPolar p) := by
      unfold logPullback laplace
      ring
    _ = _ := by rw [logX, logY, logPolar_radius_sq]

/-- Actual Cartesian harmonicity gives the flat-collar PDE at each pulled-back point. -/
theorem laplace_logPullback_eq_zero {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane)
    (hharm : laplace u (logPolar p) = 0) : laplace (logPullback u) p = 0 := by
  rw [laplace_logPullback hu, hharm, mul_zero]

end ArithCoh.Archimedean.WentworthCollar

end
