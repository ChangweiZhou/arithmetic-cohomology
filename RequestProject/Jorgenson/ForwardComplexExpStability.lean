module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Jorgenson forward: an actual complex exponential perturbation inequality

Mathlib already proves the unrestricted exponential remainder bound
`Complex.norm_exp_sub_sum_le_norm_mul_exp`.  Taking its first term gives
an estimate valid for arbitrary complex increments, not only small ones.
The Gaussian-margin theorem then converts it to a summable heat-type
bound.  No theta-convergence or Fay-geometric assertion is assumed.

These source-level proofs require Lean elaboration; the authoring runtime
has neither Lean nor its pinned Mathlib checkout.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Unrestricted complex exponential first-order remainder estimate. -/
theorem complexExp_sub_one_global (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  simpa using (Complex.norm_exp_sub_sum_le_norm_mul_exp w 1)

/-- Difference estimate along an arbitrary complex increment, derived
from an existing Mathlib exponential-series theorem. -/
theorem complexExp_increment_lipschitz (z w : ℂ) :
    ‖Complex.exp (z + w) - Complex.exp z‖ ≤
      Real.exp z.re * ‖w‖ * Real.exp ‖w‖ := by
  calc
    ‖Complex.exp (z + w) - Complex.exp z‖ =
        ‖Complex.exp z * (Complex.exp w - 1)‖ := by
          rw [Complex.exp_add]
          ring
    _ = Real.exp z.re * ‖Complex.exp w - 1‖ := by
          rw [norm_mul, Complex.norm_exp]
    _ ≤ Real.exp z.re * (‖w‖ * Real.exp ‖w‖) :=
          mul_le_mul_of_nonneg_left (complexExp_sub_one_global w)
            (Real.exp_pos _).le
    _ = Real.exp z.re * ‖w‖ * Real.exp ‖w‖ := by ring

/-- If the base exponent has Gaussian decay, and the complex increment
uses at most half its coercivity margin, its exponential difference
retains half that margin.  This is the pointwise analytic estimate
needed for a Fay-period perturbation, without any unproved smoothness
hypothesis. -/
theorem complexExp_gaussian_margin (z w : ℂ) (lambda delta Q : ℝ)
    (hQ : 0 ≤ Q) (hdelta : 0 ≤ delta) (hsmall : 2 * delta ≤ lambda)
    (hz : z.re ≤ -Real.pi * lambda * Q)
    (hw : ‖w‖ ≤ Real.pi * delta * Q) :
    ‖Complex.exp (z + w) - Complex.exp z‖ ≤
      (Real.pi * delta * Q) *
        Real.exp (-Real.pi * (lambda / 2) * Q) := by
  have hpositive : 0 ≤ Real.pi * delta * Q :=
    mul_nonneg (mul_nonneg Real.pi_pos.le hdelta) hQ
  have hexpBase : Real.exp z.re ≤
      Real.exp (-Real.pi * lambda * Q) := Real.exp_le_exp.mpr hz
  have hexpIncrement : Real.exp ‖w‖ ≤
      Real.exp (Real.pi * delta * Q) := Real.exp_le_exp.mpr hw
  have hmargin : -Real.pi * (lambda - delta) * Q ≤
      -Real.pi * (lambda / 2) * Q := by
    have hh : 0 ≤ lambda / 2 - delta := by linarith
    have hprod := mul_nonneg (mul_nonneg Real.pi_pos.le hh) hQ
    nlinarith
  calc
    ‖Complex.exp (z + w) - Complex.exp z‖ ≤
        Real.exp z.re * ‖w‖ * Real.exp ‖w‖ :=
          complexExp_increment_lipschitz z w
    _ ≤ Real.exp (-Real.pi * lambda * Q) *
          (Real.pi * delta * Q) * Real.exp (Real.pi * delta * Q) := by
          have hE : 0 ≤ Real.exp ‖w‖ := (Real.exp_pos _).le
          have hA : 0 ≤ Real.exp (-Real.pi * lambda * Q) := (Real.exp_pos _).le
          calc
            Real.exp z.re * ‖w‖ * Real.exp ‖w‖ ≤
                Real.exp z.re * (Real.pi * delta * Q) * Real.exp ‖w‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) hE
            _ ≤ Real.exp (-Real.pi * lambda * Q) *
                  (Real.pi * delta * Q) * Real.exp ‖w‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hexpBase hpositive) hE
            _ ≤ Real.exp (-Real.pi * lambda * Q) *
                  (Real.pi * delta * Q) * Real.exp (Real.pi * delta * Q) := by
              exact mul_le_mul_of_nonneg_left hexpIncrement
                (mul_nonneg hA hpositive)
    _ = (Real.pi * delta * Q) *
          Real.exp (-Real.pi * (lambda - delta) * Q) := by
          rw [show -Real.pi * (lambda - delta) * Q =
              -Real.pi * lambda * Q + Real.pi * delta * Q by ring,
              Real.exp_add]
          ring
    _ ≤ (Real.pi * delta * Q) *
          Real.exp (-Real.pi * (lambda / 2) * Q) := by
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hmargin) hpositive

end ArithCoh.Jorgenson.ForwardThetaGaussian
