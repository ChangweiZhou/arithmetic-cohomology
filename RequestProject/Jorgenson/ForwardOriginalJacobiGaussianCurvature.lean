module

public import RequestProject.Jorgenson.ForwardOriginalJacobiThetaMetricDescent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Chern curvature of the ACTUAL elliptic theta-metric Gaussian factor

The original theta-squared metric already constructed is

 h(z,tau)=sqrt(b)*exp(-2*pi*(Im z)^2/b)*|theta(z,tau)|²,
 b=Im tau>0.

Its nonholomorphic logarithmic potential is the ACTUAL Gaussian
G_b(y)=-2*pi*y²/b. This module computes its ordinary real first
and second derivatives. Off theta=0 the holomorphic |theta|²
term has vanishing local ∂∂bar, so the Gaussian Hessian fixes
the elliptic theta-line Chern form density.

With c1(L,h)=-(i/2*pi)∂∂bar log(h),
the coefficient relative to dx∧dy is

  -G_b''(y)/(4*pi)=1/b,

which integrates to degree one over the fundamental period
parallelogram of Euclidean area b.

This verifies the explicit differential and 2*pi coefficient.
It is NOT a Quillen local-family-index theorem nor a canonical
Faltings determinant-line isometry; no such endpoint is assumed.

No Lean compilation or CI run; source-level candidate only.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaMetric

/-- The genuine nonholomorphic log-Gaussian contribution from the
original normalized theta-squared metric on the elliptic torus. -/
def originalJacobiLogGaussian (b y : ℝ) : ℝ :=
  -2 * Real.pi * y ^ 2 / b

theorem originalJacobiLogGaussian_hasDerivAt
    (b y : ℝ) (hb : b ≠ 0) :
    HasDerivAt (originalJacobiLogGaussian b)
      (-4 * Real.pi * y / b) y := by
  have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
    convert hasDerivAt_pow 2 y using 1
    push_cast
    ring
  have h := ((h0.const_mul (-2 * Real.pi)).div_const b)
  convert h using 1 <;> simp [originalJacobiLogGaussian] <;> ring

theorem originalJacobiLogGaussian_deriv
    (b y : ℝ) (hb : b ≠ 0) :
    deriv (originalJacobiLogGaussian b) y =
      -4 * Real.pi * y / b :=
  (originalJacobiLogGaussian_hasDerivAt b y hb).deriv

theorem originalJacobiLogGaussian_secondDeriv
    (b y : ℝ) (hb : b ≠ 0) :
    deriv (fun x : ℝ => deriv (originalJacobiLogGaussian b) x) y =
      -4 * Real.pi / b := by
  have hfun :
      (fun x : ℝ => deriv (originalJacobiLogGaussian b) x) =
        fun x : ℝ => -4 * Real.pi * x / b := by
    funext x
    exact originalJacobiLogGaussian_deriv b x hb
  rw [hfun]
  have h : HasDerivAt (fun x : ℝ => -4 * Real.pi * x / b)
      (-4 * Real.pi / b) y := by
    convert ((hasDerivAt_id y).const_mul (-4 * Real.pi)).div_const b
      using 1 <;> simp <;> ring
  exact h.deriv

/-- The exact Chern density of the original elliptic theta Gaussian:
minus one-quarter-pi times its genuine second derivative. -/
theorem originalJacobiGaussian_chern_density
    (b y : ℝ) (hb : 0 < b) :
    -(deriv (fun x : ℝ =>
        deriv (originalJacobiLogGaussian b) x) y) /
      (4 * Real.pi) = 1 / b := by
  rw [originalJacobiLogGaussian_secondDeriv b y hb.ne']
  field_simp [hb.ne', Real.pi_ne_zero]

/-- The period parallelogram has Euclidean area b; the actual Chern
density 1/b consequently has integral/topological degree one.
This is the scalar normalization needed for elliptic theta-line
descent, not a statement about the Quillen metric. -/
theorem originalJacobiGaussian_chern_degree_one
    (b : ℝ) (hb : 0 < b) :
    b * (-(deriv (fun x : ℝ =>
        deriv (originalJacobiLogGaussian b) x) 0) /
      (4 * Real.pi)) = 1 := by
  rw [originalJacobiGaussian_chern_density b 0 hb]
  exact mul_one_div_cancel hb.ne'

end ArithCoh.Jorgenson.ForwardThetaMetric
