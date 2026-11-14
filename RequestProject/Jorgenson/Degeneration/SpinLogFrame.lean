module

public import RequestProject.Jorgenson.Degeneration.CylinderAngularModes
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # The square-root frame on a punctured complex coordinate

The trivial holomorphic line in the z coordinate has the explicit tensor-square
identification e ⊗ e ↦ dz. On the logarithmic cover z = exp(w), its pulled-back
square-root frame is exp(w/2)e. Its square is the actual differential of exp,
and a full imaginary turn changes its sign. Thus a single-valued z-coordinate
section has anti-periodic coefficients in this logarithmic frame.

This constructs the local square-root identification and its deck law. A global
spin structure on a plumbing fibre and the spinor Laplacian are separate work.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The coordinate covector c dz, as an actual continuous complex-linear map. -/
def coordinateCovector (c : ℂ) : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ

@[simp] theorem coordinateCovector_apply (c z : ℂ) : coordinateCovector c z = c * z := by
  simp [coordinateCovector]

/-- Every complex covector is uniquely its coefficient times dz. -/
def coordinateCovectorEquiv : ℂ ≃ₗ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun := coordinateCovector
  invFun := fun T => T 1
  left_inv c := by simp
  right_inv T := by
    ext z
    simpa using (T.map_smul z (1 : ℂ)).symm
  map_add' a b := by ext z; simp [add_mul]
  map_smul' a b := by ext z; simp [mul_assoc]

/-- The actual tensor square of the trivial line is the coordinate cotangent line. -/
def squareEquiv : ℂ ⊗[ℂ] ℂ ≃ₗ[ℂ] (ℂ →L[ℂ] ℂ) :=
  (TensorProduct.lid ℂ ℂ).trans coordinateCovectorEquiv

@[simp] theorem squareEquiv_tmul (a b z : ℂ) :
    squareEquiv (a ⊗ₜ[ℂ] b) z = a * b * z := by
  simp [squareEquiv, coordinateCovectorEquiv]

/-- Square-root multiplier of the logarithmic covering's differential. -/
def logHalfFrame (w : ℂ) : ℂ := Complex.exp (w / 2)

theorem logHalfFrame_ne_zero (w : ℂ) : logHalfFrame w ≠ 0 := Complex.exp_ne_zero _

theorem logHalfFrame_square (w : ℂ) : logHalfFrame w ^ 2 = Complex.exp w := by
  rw [logHalfFrame, sq, ← Complex.exp_add]
  congr 1
  ring

/-- Squaring the pulled-back frame gives the genuine differential of exp. -/
theorem logHalfFrame_differential (w : ℂ) :
    squareEquiv (logHalfFrame w ⊗ₜ[ℂ] logHalfFrame w) =
      fderiv ℂ Complex.exp w := by
  ext z
  simp only [squareEquiv_tmul, ← sq, logHalfFrame_square]
  simpa using congrArg (fun T : ℂ →L[ℂ] ℂ => T z) (Complex.hasFDerivAt_exp w).fderiv.symm

theorem logHalfFrame_holomorphic : Differentiable ℂ logHalfFrame :=
  Complex.differentiable_exp.comp (differentiable_id.div_const 2)

/-- The logarithmic spin frame has monodromy minus one. -/
theorem logHalfFrame_deck (w : ℂ) :
    logHalfFrame (w + 2 * Real.pi * Complex.I) = -logHalfFrame w := by
  have h : (w + 2 * Real.pi * Complex.I) / 2 =
      w / 2 + Real.pi * Complex.I := by ring
  rw [logHalfFrame, h, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rfl

/-- Coefficient of the pullback of a single-valued z-coordinate spin section,
in the constant square-root frame for dw. -/
def logCoefficient (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  f (Complex.exp w) * logHalfFrame w

theorem logCoefficient_deck (f : ℂ → ℂ) (w : ℂ) :
    logCoefficient f (w + 2 * Real.pi * Complex.I) = -logCoefficient f w := by
  have h : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [logCoefficient, h, logHalfFrame_deck, mul_neg]

/-- Exact reconstruction, so the anti-periodic coefficient is not an extra input. -/
theorem logCoefficient_reconstruct (f : ℂ → ℂ) (w : ℂ) :
    logCoefficient f w / logHalfFrame w = f (Complex.exp w) := by
  exact mul_div_cancel_right₀ _ (logHalfFrame_ne_zero w)

end ArithCoh.Jorgenson.Degeneration.Spin
