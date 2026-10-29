module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderDeckQuotient
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! # Genuine hyperbolic metric bounds for the cylinder deck action

The distance here is mathlib's hyperbolic distance on the actual upper half-plane,
not the Euclidean subspace distance or a supplied comparison function.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

theorem log_point_im (ℓ r θ : ℝ) :
    Real.log (point ℓ r θ).im = ℓ * θ - Real.log (Real.cosh r) := by
  rw [point_im, y, Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

/-- The actual hyperbolic metric controls the logarithmic cusp height. -/
theorem point_log_height_le_distance (ℓ r θ s φ : ℝ) :
    |ℓ * (θ - φ) - Real.log (Real.cosh r) + Real.log (Real.cosh s)| ≤
      dist (point ℓ r θ) (point ℓ s φ) := by
  have h := UpperHalfPlane.dist_log_im_le (point ℓ r θ) (point ℓ s φ)
  rw [Real.dist_eq, log_point_im, log_point_im] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Explicit deck-distance control for the actual periodization variable. -/
theorem point_deck_log_height_le_distance (ℓ r θ s φ : ℝ) (n : ℤ) :
    |ℓ * (θ - φ - n) - Real.log (Real.cosh r) + Real.log (Real.cosh s)| ≤
      dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) := by
  rw [hyperbolicDilation_point]
  convert point_log_height_le_distance ℓ r θ s (φ + n) using 1 <;> congr 1 <;> ring

/-- Actual deck dilations preserve the hyperbolic distance. -/
theorem hyperbolicDilation_isometry (ℓ t : ℝ) : Isometry (hyperbolicDilation ℓ t) := by
  convert UpperHalfPlane.isometry_pos_mul ⟨Real.exp (ℓ * t), Real.exp_pos _⟩ using 1

/-- The core orbit has exactly the model length parameter in the actual hyperbolic metric. -/
theorem core_distance (ℓ θ φ : ℝ) :
    dist (point ℓ 0 θ) (point ℓ 0 φ) = |ℓ| * |θ - φ| := by
  have h := (UpperHalfPlane.isometry_vertical_line 0).dist_eq (ℓ * θ) (ℓ * φ)
  have he (u : ℝ) : point ℓ 0 u = UpperHalfPlane.mk ⟨0, Real.exp (ℓ * u)⟩ (Real.exp_pos _) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [point, x, y]
  rw [he, he, h, Real.dist_eq, ← mul_sub, abs_mul]

end ArithCoh.Jorgenson.Degeneration.Cylinder
