module

public import RequestProject.Archimedean.WentworthDecayingFourierTest

set_option autoImplicit false

/-!
# Real growing harmonic tests on the genuine logarithmic annulus

Reflect the ALREADY-CONSTRUCTED decaying signed-frequency harmonic
Fourier test about its original reference circle. Reflection is an
actual coordinate transformation of the smooth field. This gives
the complementary growing solution, with its correct radial normal
and both Fourier orientations, without an assumed Fourier ODE.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle

/-- Original signed-frequency real cosine/sine growing harmonic test. -/
def growingModePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) : Plane → ℝ :=
  radialReflectField b (decayingModePart L n b)

/-- Explicit REAL Fourier mode and the correct growing exponential. -/
theorem growingModePart_value
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t θ : ℝ) :
    growingModePart L n b (t, θ) =
      Real.exp (frequency n * (t - b)) * L (fourier n (θ : Angle)) := by
  change decayingModePart L n b (2 * b - t, θ) = _
  rw [decayingModePart_value]
  have he : b - (2 * b - t) = t - b := by ring
  rw [he]

/-- C² regularity is inherited from the original genuine disk polynomial. -/
theorem growingModePart_contDiff
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    ContDiff ℝ 2 (growingModePart L n b) :=
  radialReflectField_contDiff b (decayingModePart_contDiff L n b)

/-- Reflection preserves the actual Cartesian log-radius Laplacian. -/
theorem growingModePart_laplace
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) (p : Plane) :
    laplace (growingModePart L n b) p = 0 := by
  change laplace (radialReflectField b (decayingModePart L n b)) p = 0
  rw [laplace_radialReflectField b (decayingModePart_contDiff L n b),
    decayingModePart_laplace]

/-- The original angular quotient period is unchanged by reflection. -/
theorem growingModePart_periodic
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t : ℝ) :
    Function.Periodic (fun θ => growingModePart L n b (t, θ))
      (2 * Real.pi) :=
  decayingModePart_periodic L n b (2 * b - t)

/-- Exact original real boundary cosine/sine at the reference radius. -/
theorem growingModePart_boundary
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b θ : ℝ) :
    growingModePart L n b (b, θ) = L (fourier n (θ : Angle)) := by
  rw [growingModePart_value]
  simp

/-- The reflected radial derivative acquires the growing +|n| sign. -/
theorem growingModePart_dx
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b t θ : ℝ) :
    dx (growingModePart L n b) (t, θ) =
      frequency n * growingModePart L n b (t, θ) := by
  change dx (radialReflectField b (decayingModePart L n b)) (t, θ) = _
  rw [dx_radialReflectField b
    ((decayingModePart_contDiff L n b).differentiable (by norm_num)),
    decayingModePart_dx]
  change -(-(frequency n) * decayingModePart L n b (2 * b - t, θ)) =
    frequency n * decayingModePart L n b (2 * b - t, θ)
  ring

end ArithCoh.Archimedean.WentworthCollar
end
