module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

/-!
# The hyperbolic cylinder in Fermi coordinates

The map `point ℓ r θ` lands in the actual upper half-plane. Translation of θ
by one acts by the hyperbolic dilation z ↦ exp(ℓ) z. Its pullback of the
Poincaré quadratic form (dx² + dy²)/y² is dr² + ℓ² cosh²(r) dθ².
Thus θ has period one and the core circle has length ℓ (for ℓ > 0).

This constructs the local cylinder model needed for Jorgenson §4. It does
not construct a compact degenerating surface, prove uniformization, or
compare the surface's metric with this model (Wolpert's theorem).
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Cylinder

/-- Euclidean horizontal coordinate of the Fermi parametrization. -/
def x (ℓ r θ : ℝ) : ℝ := Real.exp (ℓ * θ) * (Real.sinh r / Real.cosh r)

/-- Euclidean vertical coordinate of the Fermi parametrization. -/
def y (ℓ r θ : ℝ) : ℝ := Real.exp (ℓ * θ) / Real.cosh r

theorem y_pos (ℓ r θ : ℝ) : 0 < y ℓ r θ :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- The actual upper-half-plane point, before taking the cyclic quotient. -/
def point (ℓ r θ : ℝ) : UpperHalfPlane :=
  ⟨⟨x ℓ r θ, y ℓ r θ⟩, y_pos ℓ r θ⟩

theorem point_re (ℓ r θ : ℝ) : (point ℓ r θ).re = x ℓ r θ := rfl

theorem point_im (ℓ r θ : ℝ) : (point ℓ r θ).im = y ℓ r θ := rfl

/-- The deck transformation is a genuine hyperbolic dilation. -/
theorem deck (ℓ r θ t : ℝ) :
    (point ℓ r (θ + t) : ℂ) = (Real.exp (ℓ * t) : ℂ) * (point ℓ r θ : ℂ) := by
  have hx : x ℓ r (θ + t) = Real.exp (ℓ * t) * x ℓ r θ := by
    simp only [x, mul_add, Real.exp_add]
    ring
  have hy : y ℓ r (θ + t) = Real.exp (ℓ * t) * y ℓ r θ := by
    simp only [y, mul_add, Real.exp_add]
    ring
  apply Complex.ext
  · change x ℓ r (θ + t) = Real.exp (ℓ * t) * x ℓ r θ - 0 * y ℓ r θ
    rw [hx]
    ring
  · change y ℓ r (θ + t) = Real.exp (ℓ * t) * y ℓ r θ + 0 * x ℓ r θ
    rw [hy]
    ring

/-- Algebraic identity used in the pullback and Laplacian computations. -/
theorem cosh_sq_sub_sinh_sq (r : ℝ) : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := by
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- Radial derivative of the horizontal coordinate. -/
theorem x_radial (ℓ r θ : ℝ) :
    HasDerivAt (fun s => x ℓ s θ) (Real.exp (ℓ * θ) / Real.cosh r ^ 2) r := by
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  convert ((Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) hc).const_mul
    (Real.exp (ℓ * θ)) using 1
  field_simp
  nlinarith [cosh_sq_sub_sinh_sq r]

/-- Radial derivative of the vertical coordinate. -/
theorem y_radial (ℓ r θ : ℝ) :
    HasDerivAt (fun s => y ℓ s θ)
      (-(Real.exp (ℓ * θ) * Real.sinh r) / Real.cosh r ^ 2) r := by
  simpa [y, div_eq_mul_inv, mul_assoc] using
    ((Real.hasDerivAt_cosh r).inv (Real.cosh_pos r).ne').const_mul (Real.exp (ℓ * θ))

theorem x_angular (ℓ r θ : ℝ) :
    HasDerivAt (x ℓ r) (ℓ * x ℓ r θ) θ := by
  convert (((hasDerivAt_id θ).const_mul ℓ).exp).mul_const
    (Real.sinh r / Real.cosh r) using 1
  simp [x]
  ring

theorem y_angular (ℓ r θ : ℝ) :
    HasDerivAt (y ℓ r) (ℓ * y ℓ r θ) θ := by
  convert (((hasDerivAt_id θ).const_mul ℓ).exp).div_const
    (Real.cosh r) using 1
  simp [y]
  ring

/-- Differential of the horizontal coordinate on a tangent vector (u,v). -/
def dx (ℓ r θ u v : ℝ) : ℝ :=
  Real.exp (ℓ * θ) / Real.cosh r ^ 2 * u + ℓ * x ℓ r θ * v

/-- Differential of the vertical coordinate on a tangent vector (u,v). -/
def dy (ℓ r θ u v : ℝ) : ℝ :=
  -(Real.exp (ℓ * θ) * Real.sinh r) / Real.cosh r ^ 2 * u + ℓ * y ℓ r θ * v

/-- Exact pullback of the Poincaré metric; no asymptotic assumptions. -/
theorem poincare_pullback (ℓ r θ u v : ℝ) :
    (dx ℓ r θ u v ^ 2 + dy ℓ r θ u v ^ 2) / y ℓ r θ ^ 2 =
      u ^ 2 + (ℓ * Real.cosh r) ^ 2 * v ^ 2 := by
  have hc := (Real.cosh_pos r).ne'
  have he := (Real.exp_pos (ℓ * θ)).ne'
  unfold dx dy x y
  field_simp
  have h := cosh_sq_sub_sinh_sq r
  nlinarith [sq_nonneg (Real.cosh r * u), sq_nonneg (Real.sinh r * u)]

/-- Warping factor of dr² + f(r)² dθ². -/
def warp (ℓ r : ℝ) : ℝ := ℓ * Real.cosh r

theorem warp_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) : 0 < warp ℓ r :=
  mul_pos hℓ (Real.cosh_pos r)

theorem warp_deriv (ℓ r : ℝ) : HasDerivAt (warp ℓ) (ℓ * Real.sinh r) r :=
  (Real.hasDerivAt_cosh r).const_mul ℓ

theorem warp_second_deriv (ℓ r : ℝ) : deriv (deriv (warp ℓ)) r = warp ℓ r := by
  have h : deriv (warp ℓ) = fun s => ℓ * Real.sinh s :=
    funext fun s => (warp_deriv ℓ s).deriv
  rw [h, ((Real.hasDerivAt_sinh r).const_mul ℓ).deriv]
  rfl

/-- Gaussian curvature -f''/f of the actual pulled-back metric is -1. -/
theorem curvature {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    -deriv (deriv (warp ℓ)) r / warp ℓ r = -1 := by
  rw [warp_second_deriv, neg_div, div_self (warp_pos hℓ r).ne']

/-- With θ of period one, the speed of the core circle is its length ℓ. -/
theorem core_warp (ℓ : ℝ) : warp ℓ 0 = ℓ := by simp [warp]

/-- The core minimizes the circumference among the coordinate circles. -/
theorem core_minimizes {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (r : ℝ) : ℓ ≤ warp ℓ r := by
  simpa [warp] using mul_le_mul_of_nonneg_left (Real.one_le_cosh r) hℓ

end ArithCoh.Jorgenson.Degeneration.Cylinder
