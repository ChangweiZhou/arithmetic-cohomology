module

public import RequestProject.Archimedean.WentworthCollarRadialTrace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
# Actual logarithmic polar coordinates in the Euclidean plane

This constructs the map `(t,θ) ↦ (exp(t) cos(θ), exp(t) sin(θ))` and computes
actual partial derivatives of the pullback of a differentiable real field.
The same Cartesian partials are used for source and target; no gradient or
coordinate-transformation equation is supplied as data.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- The actual logarithmic polar map to Cartesian Euclidean coordinates. -/
def logPolar (p : Plane) : Plane :=
  (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2)

/-- Pullback of an actual Cartesian field. -/
def logPullback (u : Plane → ℝ) (p : Plane) : ℝ := u (logPolar p)

theorem contDiff_logPolar (n : WithTop ℕ∞) : ContDiff ℝ n logPolar :=
  ((Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
    ((Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd))

theorem contDiff_logPullback {u : Plane → ℝ} {n : WithTop ℕ∞} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (logPullback u) := hu.comp (contDiff_logPolar n)

theorem differentiable_logPullback {u : Plane → ℝ} (hu : Differentiable ℝ u) :
    Differentiable ℝ (logPullback u) :=
  hu.comp ((contDiff_logPolar 1).differentiable (by norm_num))

/-- Angular periodicity comes from the actual plane map. -/
theorem logPullback_periodic (u : Plane → ℝ) (t : ℝ) :
    Function.Periodic (fun θ => logPullback u (t, θ)) (2 * Real.pi) := by
  intro θ
  simp only [logPullback, logPolar, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem apply_pair (L : Plane →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have hv : (a, b) = a • ((1, 0) : Plane) + b • ((0, 1) : Plane) := by simp
  rw [hv, map_add, map_smul, map_smul]
  rfl

/-- Actual longitudinal derivative of a Cartesian field in logarithmic coordinates. -/
theorem dx_logPullback {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dx (logPullback u) p =
      Real.exp p.1 * (Real.cos p.2 * dx u (logPolar p) + Real.sin p.2 * dy u (logPolar p)) := by
  rcases p with ⟨t, θ⟩
  have hs : HasDerivAt (fun s : ℝ => logPolar (s, θ))
      (Real.exp t * Real.cos θ, Real.exp t * Real.sin θ) t :=
    ((Real.hasDerivAt_exp t).mul_const (Real.cos θ)).prodMk
      ((Real.hasDerivAt_exp t).mul_const (Real.sin θ))
  have hd : HasDerivAt (fun s : ℝ => logPullback u (s, θ))
      (fderiv ℝ u (logPolar (t, θ)) (Real.exp t * Real.cos θ, Real.exp t * Real.sin θ)) t :=
    (hu (logPolar (t, θ))).hasFDerivAt.comp_hasDerivAt t hs
  rw [dx_eq_deriv_slice (differentiable_logPullback hu), hd.deriv, apply_pair]
  change Real.exp t * Real.cos θ * dx u (logPolar (t, θ)) +
    Real.exp t * Real.sin θ * dy u (logPolar (t, θ)) = _
  ring

/-- Actual angular derivative; the rotated direction fixes the orientation. -/
theorem dy_logPullback {u : Plane → ℝ} (hu : Differentiable ℝ u) (p : Plane) :
    dy (logPullback u) p =
      Real.exp p.1 * (-Real.sin p.2 * dx u (logPolar p) + Real.cos p.2 * dy u (logPolar p)) := by
  rcases p with ⟨t, θ⟩
  have hs : HasDerivAt (fun α : ℝ => logPolar (t, α))
      (Real.exp t * (-Real.sin θ), Real.exp t * Real.cos θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (Real.exp t)).prodMk
      ((Real.hasDerivAt_sin θ).const_mul (Real.exp t))
  have hd : HasDerivAt (fun α : ℝ => logPullback u (t, α))
      (fderiv ℝ u (logPolar (t, θ)) (Real.exp t * (-Real.sin θ), Real.exp t * Real.cos θ)) θ :=
    (hu (logPolar (t, θ))).hasFDerivAt.comp_hasDerivAt θ hs
  rw [dy_eq_deriv_slice (differentiable_logPullback hu), hd.deriv, apply_pair]
  change Real.exp t * (-Real.sin θ) * dx u (logPolar (t, θ)) +
    Real.exp t * Real.cos θ * dy u (logPolar (t, θ)) = _
  ring

end ArithCoh.Archimedean.WentworthCollar

end
