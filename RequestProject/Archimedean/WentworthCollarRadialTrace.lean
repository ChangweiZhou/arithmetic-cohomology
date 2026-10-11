module

public import RequestProject.Archimedean.WentworthCollarGreen
public import RequestProject.Archimedean.WentworthCirclePeriodicTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-!
# Actual radial differentiation and circle trace of a logarithmic collar

For the field U(r,θ)=u(log r,θ), the derivative in increasing radius is
r⁻¹ ∂ₜu. Its negative is the outward derivative at the inner boundary of an
annulus. The factor and the orientation are derived before passing to L².
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle MeasureTheory

/-- Actual longitudinal partial derivative agrees with its one-dimensional slice. -/
theorem dx_eq_deriv_slice {u : Plane → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    dx u (x, y) = deriv (fun t : ℝ => u (t, y)) x := by
  have hs : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt x hs).deriv.symm

/-- Angular periodicity also descends to the actual longitudinal derivative. -/
theorem dx_periodic {u : Plane → ℝ} (hu : Differentiable ℝ u) (T : ℝ)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T) (x : ℝ) :
    Function.Periodic (fun θ => dx u (x, θ)) T := by
  intro y
  change dx u (x, y + T) = dx u (x, y)
  rw [dx_eq_deriv_slice hu, dx_eq_deriv_slice hu]
  have heq : (fun t : ℝ => u (t, y + T)) = fun t => u (t, y) :=
    funext fun t => hper t y
  exact congrArg (fun f : ℝ → ℝ => deriv f x) heq

/-- Chain rule for the actual field in polar radius, away from the puncture. -/
theorem hasDerivAt_radial {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (ε : ℝ) (hε : ε ≠ 0) (θ : ℝ) :
    HasDerivAt (fun r : ℝ => u (Real.log r, θ))
      (ε⁻¹ * dx u (Real.log ε, θ)) ε := by
  have hs : HasDerivAt (fun r : ℝ => (Real.log r, θ)) (ε⁻¹, 0) ε :=
    (Real.hasDerivAt_log hε).prodMk (hasDerivAt_const ε θ)
  have hd := (hu (Real.log ε, θ)).hasFDerivAt.comp_hasDerivAt ε hs
  have hv : (ε⁻¹, (0 : ℝ)) = ε⁻¹ • ((1, 0) : Plane) := by simp
  rw [hv, map_smul] at hd
  exact hd

/-- Increasing logarithmic-radius derivative as a genuine complex boundary L² class. -/
def longitudinalTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) : H :=
  periodicTrace (fun θ => dx u (t, θ))
    ((contDiff_dx hu).continuous.comp (continuous_const.prodMk continuous_id))
    (dx_periodic (hu.differentiable (by norm_num)) (2 * Real.pi) hper t)

/-- The actual boundary value of the collar field as a complex L² class. -/
def boundaryTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) : H :=
  periodicTrace (fun θ => u (t, θ))
    (hu.continuous.comp (continuous_const.prodMk continuous_id)) (hper t)

/-- Exact bridge between the geometric Green boundary flux and circle L² pairing. -/
theorem boundary_longitudinal_inner (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi)) (t : ℝ) :
    inner ℂ (boundaryTrace u hu hper t) (longitudinalTrace u hu hper t) =
      (((2 * Real.pi)⁻¹ * normalFlux u (2 * Real.pi) t : ℝ) : ℂ) := by
  exact periodicTrace_inner _ _ _ _ _ _

end ArithCoh.Archimedean.WentworthCollar

end
