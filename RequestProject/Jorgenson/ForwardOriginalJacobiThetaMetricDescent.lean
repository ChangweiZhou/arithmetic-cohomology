module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Original Jacobi theta metric: exact elliptic-period descent

For b=Im(tau)>0 the *actual* two-variable Jacobi theta of Mathlib has
  theta(z+1,tau)=theta(z,tau)
  theta(z+tau,tau)=exp(-pi*i*(tau+2*z))*theta(z,tau).
These are already-proved Mathlib quasi-periodicity theorems.

For the normalized squared theta metric
  h(z,tau)=sqrt(b)*exp(-2*pi*(Im z)^2/b)*‖theta(z,tau)‖²
we derive BOTH period invariances from that actual theta series.
No period-invariance or metric comparison is assumed. The coefficient
-2*pi, including the squared-norm convention, is forced by cancellation.

This gives an elliptic Picard-torus *descent* prerequisite, NOT the
global genus-g Quillen local-index curvature or Faltings isometry.
No Lean compilation was run; source-level candidate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaMetric

open Complex

def originalJacobiThetaSquaredNorm (z tau : ℂ) : ℝ :=
  Real.sqrt tau.im *
    Real.exp (-2 * Real.pi * z.im ^ 2 / tau.im) *
      ‖jacobiTheta₂ z tau‖ ^ 2

/-- The Gaussian exponent precisely cancels the squared theta
automorphy exponent. No theta data occur in this real identity. -/
theorem originalJacobiGaussian_shift (b y : ℝ) (hb : b ≠ 0) :
    -2 * Real.pi * (y + b) ^ 2 / b +
      2 * Real.pi * (b + 2 * y) =
        -2 * Real.pi * y ^ 2 / b := by
  field_simp [hb]
  ring

/-- The Mathlib quasi-periodicity theorem gives the ACTUAL squared
norm multiplier. This is not postulated as a separate axiom. -/
theorem originalJacobiThetaSquaredNorm_multiplier (z tau : ℂ) :
    ‖jacobiTheta₂ (z + tau) tau‖ ^ 2 =
      Real.exp (2 * Real.pi * (tau.im + 2 * z.im)) *
        ‖jacobiTheta₂ z tau‖ ^ 2 := by
  rw [jacobiTheta₂_add_left', norm_mul, mul_pow]
  congr 1
  have hre :
      (-(Real.pi : ℂ) * Complex.I * (tau + 2 * z)).re =
        Real.pi * (tau.im + 2 * z.im) := by
    simp [Complex.mul_re, Complex.add_im, Complex.add_re]
    try ring
  rw [Complex.norm_exp, hre, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem originalJacobiThetaSquaredNorm_add_one (z tau : ℂ) :
    originalJacobiThetaSquaredNorm (z + 1) tau =
      originalJacobiThetaSquaredNorm z tau := by
  simp [originalJacobiThetaSquaredNorm, Complex.add_im, jacobiTheta₂_add_left]

/-- Original theta metric is invariant under z ↦ z+tau, including all
norm and log-Gaussian factors. The proof uses the *actual* theta law. -/
theorem originalJacobiThetaSquaredNorm_add_tau (z tau : ℂ)
    (hb : 0 < tau.im) :
    originalJacobiThetaSquaredNorm (z + tau) tau =
      originalJacobiThetaSquaredNorm z tau := by
  let b : ℝ := tau.im
  let y : ℝ := z.im
  have hgauss := originalJacobiGaussian_shift b y hb.ne'
  unfold originalJacobiThetaSquaredNorm
  rw [originalJacobiThetaSquaredNorm_multiplier]
  simp only [Complex.add_im]
  calc
    Real.sqrt b * Real.exp (-2 * Real.pi * (y + b) ^ 2 / b) *
        (Real.exp (2 * Real.pi * (b + 2 * y)) *
          ‖jacobiTheta₂ z tau‖ ^ 2) =
        Real.sqrt b *
          (Real.exp (-2 * Real.pi * (y + b) ^ 2 / b) *
            Real.exp (2 * Real.pi * (b + 2 * y))) *
          ‖jacobiTheta₂ z tau‖ ^ 2 := by ring
    _ = Real.sqrt b * Real.exp (-2 * Real.pi * y ^ 2 / b) *
          ‖jacobiTheta₂ z tau‖ ^ 2 := by
      rw [← Real.exp_add, hgauss]

/-- Both primitive elliptic lattice periods are consequences of the
actual Jacobi series. This is the literal elliptic descent frontier. -/
theorem originalJacobiThetaSquaredNorm_period_one (tau : ℂ) :
    Function.Periodic (fun z : ℂ => originalJacobiThetaSquaredNorm z tau) 1 := by
  intro z
  exact originalJacobiThetaSquaredNorm_add_one z tau

theorem originalJacobiThetaSquaredNorm_period_tau (tau : ℂ)
    (hb : 0 < tau.im) :
    Function.Periodic (fun z : ℂ => originalJacobiThetaSquaredNorm z tau) tau := by
  intro z
  exact originalJacobiThetaSquaredNorm_add_tau z tau hb


/-- The actual normalized theta norm is invariant under the FULL integral
period lattice m+n*tau, not just its two generators. This is deduced
from the two proved theta-automorphy generators and Periodic.int_mul;
no separate lattice-invariance field is introduced. -/
theorem originalJacobiThetaSquaredNorm_add_lattice
    (z tau : ℂ) (hb : 0 < tau.im) (m n : ℤ) :
    originalJacobiThetaSquaredNorm
        (z + ((m : ℂ) + (n : ℂ) * tau)) tau =
      originalJacobiThetaSquaredNorm z tau := by
  let f : ℂ → ℝ := fun v => originalJacobiThetaSquaredNorm v tau
  have hm : Function.Periodic f (m : ℂ) := by
    simpa only [Int.cast_mul, mul_one] using
      (originalJacobiThetaSquaredNorm_period_one tau).int_mul m
  have hn : Function.Periodic f ((n : ℂ) * tau) := by
    simpa only [Int.cast_mul] using
      (originalJacobiThetaSquaredNorm_period_tau tau hb).int_mul n
  exact (hm.add_period hn) z

end ArithCoh.Jorgenson.ForwardThetaMetric
