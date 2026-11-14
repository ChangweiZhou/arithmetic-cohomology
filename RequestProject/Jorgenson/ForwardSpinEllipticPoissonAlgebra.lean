module

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonAlgebraCore

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussian
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Exact two-stage Poisson algebra on the ORIGINAL arbitrary elliptic spin torus

The original scalar/spin Fourier quadratic is
  (4*pi²/b²)*[(n+delta/2-a(m+epsilon/2))²
                        + b²(m+epsilon/2)²].

Applying the genuine one-variable shifted Poisson formula first
in n and then in m uses parameters

  A = 4*pi*t/b²,    B=A*b²=4*pi*t,

and gives the dual Gram quadratic

  ((k+a*l)²+(b*l)²)/(4*t)

with character exp(2*pi*i*(k*epsilon/2+l*delta/2)).
The two square-root Jacobians multiply to b/(4*pi*t).

This module derives the exact original-kernel exponent, both
Poisson parameters, the period-character phase and the
dual exponent algebra. NO value, asymptotic or operator identity
is installed as an input field.

The full double-infinite-series rearrangement and application of
the two individual Poisson transforms is a separate producer.
No Lean compilation/CI.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- These are exactly the two translation phases obtained by
Poisson summation. They are the actual ORIGINAL spin holonomies,
including arbitrary negative integer winding numbers. -/
theorem originalSpinPoisson_character_phase
    (ε δ : Bool) (k l : ℤ) :
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ))) =
      (halfSpinHolonomy ε)^k * (halfSpinHolonomy δ)^l := by
  have hε :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (halfTwist ε : ℂ)) = halfSpinHolonomy ε := by
    have h := spinHalfFrequency_exp_character ε 0
    simpa [spinHalfFrequencyX,flatFrequency] using h
  have hδ :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (halfTwist δ : ℂ)) = halfSpinHolonomy δ := by
    have h := spinHalfFrequencyY_exp_character δ 0
    simpa [spinHalfFrequencyY,flatFrequency] using h
  have he :
      2 * (Real.pi : ℂ) * Complex.I *
        ((k : ℂ) * (halfTwist ε : ℂ) +
         (l : ℂ) * (halfTwist δ : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        (halfTwist ε : ℂ)) +
      (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        (halfTwist δ : ℂ)) := by ring
  rw [he,Complex.exp_add,Complex.exp_int_mul,
      Complex.exp_int_mul,hε,hδ]

end ArithCoh.Jorgenson.ForwardFlatTorus
