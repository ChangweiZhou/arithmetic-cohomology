module

public import RequestProject.Archimedean.WentworthCircleFourier
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift

set_option autoImplicit false

/-!
# Actual differential energy and flux in flat collar coordinates

The coordinates are logarithmic radius and angle. Partial derivatives below
are the actual Fréchet derivatives of a real C² function, not supplied arrays.
The squared gradient is the Euclidean-coordinate Dirichlet energy density.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

abbrev Plane := ℝ × ℝ

def dx (u : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ u p (1, 0)
def dy (u : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ u p (0, 1)
def energy (u : Plane → ℝ) (p : Plane) : ℝ := dx u p ^ 2 + dy u p ^ 2
def laplace (u : Plane → ℝ) (p : Plane) : ℝ := dx (dx u) p + dy (dy u) p

def fluxX (u : Plane → ℝ) (p : Plane) : ℝ := u p * dx u p
def fluxY (u : Plane → ℝ) (p : Plane) : ℝ := u p * dy u p

theorem energy_nonneg (u : Plane → ℝ) (p : Plane) : 0 ≤ energy u p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem contDiff_dx {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (dx u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_dy {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (dy u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_fluxX {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (fluxX u) :=
  (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (contDiff_dx hu)

theorem contDiff_fluxY {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (fluxY u) :=
  (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (contDiff_dy hu)

/-- The divergence is computed from the actual derivatives, including the
Laplacian term. Harmonicity has not been assumed in this identity. -/
theorem divergence_flux {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (p : Plane) :
    dx (fluxX u) p + dy (fluxY u) p = energy u p + u p * laplace u p := by
  have hdu := (hu.differentiable (by norm_num)).differentiableAt (x := p)
  have hdx := ((contDiff_dx hu).differentiable (by norm_num)).differentiableAt (x := p)
  have hdy := ((contDiff_dy hu).differentiable (by norm_num)).differentiableAt (x := p)
  change (fderiv ℝ (fun q => u q * dx u q) p) (1, 0) +
      (fderiv ℝ (fun q => u q * dy u q) p) (0, 1) = _
  rw [fderiv_fun_mul hdu hdx, fderiv_fun_mul hdu hdy]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change u p * dx (dx u) p + dx u p * dx u p +
      (u p * dy (dy u) p + dy u p * dy u p) = _
  unfold energy laplace
  ring

/-- Actual angular partial derivative agrees with differentiation of a slice. -/
theorem dy_eq_deriv_slice {u : Plane → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    dy u (x, y) = deriv (fun θ : ℝ => u (x, θ)) y := by
  have hs : HasDerivAt (fun θ : ℝ => (x, θ)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hu (x, y)).hasFDerivAt.comp_hasDerivAt y hs).deriv.symm

/-- Smooth periodic boundary data have periodic angular derivatives. -/
theorem dy_periodic {u : Plane → ℝ} (hu : Differentiable ℝ u) (T : ℝ)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T) (x : ℝ) :
    Function.Periodic (fun θ => dy u (x, θ)) T := by
  intro y
  change dy u (x, y + T) = dy u (x, y)
  rw [dy_eq_deriv_slice hu, dy_eq_deriv_slice hu]
  have heq : (fun θ : ℝ => u (x, θ + T)) = fun θ => u (x, θ) := funext (hper x)
  have h := congrArg (fun f : ℝ → ℝ => deriv f y) heq
  exact (deriv_comp_add_const (fun θ : ℝ => u (x, θ)) T y).symm.trans h

theorem fluxY_periodic {u : Plane → ℝ} (hu : Differentiable ℝ u) (T : ℝ)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T) (x : ℝ) :
    Function.Periodic (fun θ => fluxY u (x, θ)) T := by
  intro y
  change u (x, y + T) * dy u (x, y + T) = u (x, y) * dy u (x, y)
  have h0 : u (x, y + T) = u (x, y) := hper x y
  have h1 : dy u (x, y + T) = dy u (x, y) := dy_periodic hu T hper x y
  rw [h0, h1]

end ArithCoh.Archimedean.WentworthCollar

end
