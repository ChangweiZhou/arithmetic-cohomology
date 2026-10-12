module

public import RequestProject.Archimedean.WentworthLogPolarDifferential

set_option autoImplicit false

/-!
# Actual Dirichlet energy under logarithmic polar pullback

The conformal factor is proved from the actual derivative formulas. This is
the pointwise energy transformation needed to identify the flat-cylinder
Green integral with an actual Euclidean annulus integral.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- The coordinate point lies on the radius-exp(t) Euclidean circle. -/
theorem logPolar_radius_sq (p : Plane) :
    (logPolar p).1 ^ 2 + (logPolar p).2 ^ 2 = Real.exp (2 * p.1) := by
  have ht := Real.cos_sq_add_sin_sq p.2
  rw [two_mul, Real.exp_add]
  change (Real.exp p.1 * Real.cos p.2) ^ 2 + (Real.exp p.1 * Real.sin p.2) ^ 2 = _
  calc
    _ = Real.exp p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
    _ = Real.exp p.1 * Real.exp p.1 := by rw [ht]; ring

/-- The actual squared Cartesian gradient transforms by the conformal factor exp(2t). -/
theorem energy_logPullback {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    energy (logPullback u) p = Real.exp (2 * p.1) * energy u (logPolar p) := by
  rw [energy, dx_logPullback hu, dy_logPullback hu]
  rw [two_mul, Real.exp_add]
  unfold energy
  calc
    _ = Real.exp p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) *
      (dx u (logPolar p) ^ 2 + dy u (logPolar p) ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

/-- A Cartesian C² field gives actual smooth periodic data to the checked collar calculus. -/
theorem logPullback_collar_inputs {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (logPullback u) ∧
      (∀ t, Function.Periodic (fun θ => logPullback u (t, θ)) (2 * Real.pi)) :=
  ⟨contDiff_logPullback hu, logPullback_periodic u⟩

end ArithCoh.Archimedean.WentworthCollar

end
