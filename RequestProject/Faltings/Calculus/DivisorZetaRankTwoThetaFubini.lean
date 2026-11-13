module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 Z07: identify rank-two theta with an ACTUAL lattice sum

The prior DiagonalThetaPoisson module proves Poisson inversion for
finite products of one-dimensional Gaussian theta series. To
identify that product with a lattice theta function one must
actually establish Fubini, not merely declare it by notation.

For the rank-two square lattice Z x Z, we prove EXACTLY

  Σ_((m,n)∈Z²) exp(-π t(m²+n²))
    = (Σ_(m∈Z) exp(-π t m²))².

We use ℝ≥0∞ to make Tonelli unconditional. Every individual term
is positive, and the statement is true without assuming the
series converges; if both sides are infinite the equality remains
an honest extended-nonnegative Fubini theorem. This makes the
sum/product identification an OUTPUT rather than an assumption.

Subsequent analysis must prove finite-valuedness for t>0 and
translate the ENNReal sum to the real theta series used by
Poisson. In arbitrary rank n, iterate this sigma/product argument.
Mellin continuation, actual O_K-unit quotient and Green metric
remain separate Z07 obligations. Source WIP, not compiled.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

noncomputable def integerGaussianThetaENNReal (t : ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ,
    ENNReal.ofReal (Real.exp (-Real.pi * t * (m : ℝ)^2))

noncomputable def rankTwoGaussianThetaENNReal (t : ℝ) : ℝ≥0∞ :=
  ∑' p : ℤ × ℤ,
    ENNReal.ofReal
      (Real.exp (-Real.pi * t *
        ((p.1 : ℝ)^2 + (p.2 : ℝ)^2)))

/-- Exact rank-two lattice Gaussian Fubini identity; no
summability, "zeta pole", or theta-modularity premise. -/
theorem rankTwoGaussianTheta_Fubini (t : ℝ) :
    rankTwoGaussianThetaENNReal t =
      (integerGaussianThetaENNReal t)^2 := by
  have hTerm (m n : ℤ) :
      ENNReal.ofReal (Real.exp (-Real.pi*t*
        ((m:ℝ)^2+(n:ℝ)^2))) =
      ENNReal.ofReal (Real.exp (-Real.pi*t*(m:ℝ)^2)) *
        ENNReal.ofReal (Real.exp (-Real.pi*t*(n:ℝ)^2)) := by
    rw [show -Real.pi*t*((m:ℝ)^2+(n:ℝ)^2) =
        -Real.pi*t*(m:ℝ)^2 + -Real.pi*t*(n:ℝ)^2 by ring]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    rankTwoGaussianThetaENNReal t =
      ∑' m : ℤ, ∑' n : ℤ,
        ENNReal.ofReal (Real.exp (-Real.pi*t*(m:ℝ)^2)) *
          ENNReal.ofReal (Real.exp (-Real.pi*t*(n:ℝ)^2)) := by
      unfold rankTwoGaussianThetaENNReal
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro m
      apply tsum_congr
      intro n
      exact hTerm m n
    _ = (∑' m : ℤ,
          ENNReal.ofReal (Real.exp (-Real.pi*t*(m:ℝ)^2))) *
        (∑' n : ℤ,
          ENNReal.ofReal (Real.exp (-Real.pi*t*(n:ℝ)^2))) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = (integerGaussianThetaENNReal t)^2 := by
      unfold integerGaussianThetaENNReal
      ring

end ArithCoh.Faltings.Calculus
