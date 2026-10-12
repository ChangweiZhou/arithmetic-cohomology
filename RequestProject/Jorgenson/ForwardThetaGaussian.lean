module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Jorgenson forward sweep: the first theta degeneration identities

Paper: section 2, Propositions 2.1-2.2 and Theorem 2.4.

A non-separating period matrix has a growing scalar imaginary block and a
bounded off-diagonal block.  In one real coordinate the imaginary part of
its theta exponent is the quadratic form `plumbingQuadratic`.  Completing
its square gives an exact product of a transverse Gaussian and a normal
Gaussian, with the correct Schur complement.  This is the first algebraic
ingredient in the Fourier-Jacobi proof of the non-separating theta limit.

The separating case has block-diagonal periods: finite theta sums factor
EXACTLY.  Hence it must not be assigned the logarithmic term of a
non-separating node. The manuscript's Theorem 2.4 must be used with this
distinction; compare Proposition 2.1 vs Proposition 2.2.

These are actual algebraic identities, not assertions of the missing
holomorphic period-matrix asymptotics, infinite theta-sum domination, or
spin/theta characteristic continuation.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Two-dimensional non-separating plumbing quadratic. The upper-left block
is `a`, the off-diagonal is `a*d`, and the lower-right block is `a*d² + k`.
Here `k` is the Schur complement and grows along the pinched cycle. -/
def plumbingQuadratic (a d k x n : ℝ) : ℝ :=
  a * x ^ 2 + 2 * a * d * x * n + (a * d ^ 2 + k) * n ^ 2

/-- Exact Fourier-Jacobi square completion; no positivity assumption. -/
theorem plumbingQuadratic_complete_square (a d k x n : ℝ) :
    plumbingQuadratic a d k x n =
      a * (x + d * n) ^ 2 + k * n ^ 2 := by
  unfold plumbingQuadratic
  ring

/-- The non-separating normal-mode coefficient controls the full exponent. -/
theorem plumbingQuadratic_ge_normal (a d k x n : ℝ) (ha : 0 ≤ a) :
    k * n ^ 2 ≤ plumbingQuadratic a d k x n := by
  rw [plumbingQuadratic_complete_square]
  exact le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg _))

/-- Exact factorization of the positive Gaussian into transverse and
normal terms. This retains the Schur complement `k`, not the raw diagonal
coefficient `a*d²+k`; the distinction matters for uniform tail bounds. -/
theorem gaussian_FourierJacobi_factor (a d k x n : ℝ) :
    Real.exp (-Real.pi * plumbingQuadratic a d k x n) =
      Real.exp (-Real.pi * a * (x + d * n) ^ 2) *
        Real.exp (-Real.pi * k * n ^ 2) := by
  calc
    Real.exp (-Real.pi * plumbingQuadratic a d k x n) =
        Real.exp ((-Real.pi * a * (x + d * n) ^ 2) +
          (-Real.pi * k * n ^ 2)) := by
            congr 1
            rw [plumbingQuadratic_complete_square]
            ring
    _ = Real.exp (-Real.pi * a * (x + d * n) ^ 2) *
          Real.exp (-Real.pi * k * n ^ 2) := Real.exp_add _ _

/-- Normal-mode Gaussian suppression: the Schur complement alone controls
all the Fourier modes with nonzero pinching index. -/
theorem gaussian_le_normal (a d k x n : ℝ) (ha : 0 ≤ a) :
    Real.exp (-Real.pi * plumbingQuadratic a d k x n) ≤
      Real.exp (-Real.pi * k * n ^ 2) := by
  have h := plumbingQuadratic_ge_normal a d k x n ha
  have hmul := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr Real.pi_pos.le)
  apply Real.exp_le_exp.mpr
  simpa only [mul_assoc] using hmul

/-- The first Fourier--Jacobi splitting, at the level of an honest
finite partial lattice sum. Passing to the full theta function requires
summability, not merely this algebraic identity. -/
theorem finite_FourierJacobi_splitting
    (S : Finset ℝ) (a d k n : ℝ) :
    (∑ x ∈ S, Real.exp (-Real.pi * plumbingQuadratic a d k x n)) =
      (∑ x ∈ S, Real.exp (-Real.pi * a * (x + d * n) ^ 2)) *
        Real.exp (-Real.pi * k * n ^ 2) := by
  rw [Finset.sum_mul]
  simp_rw [gaussian_FourierJacobi_factor]

/-- Normalized theta norms also factor for a block-diagonal (separating)
period, once the analytic theta product is established.  The scalar
factors `a,b` stand for determinants of the two positive imaginary blocks. -/
theorem finite_theta_norm_separating_factor
    (a b : ℝ) (ha : 0 ≤ a) (z w : ℂ) :
    Real.sqrt (a * b) * ‖z * w‖ ^ 2 =
      (Real.sqrt a * ‖z‖ ^ 2) * (Real.sqrt b * ‖w‖ ^ 2) := by
  rw [Real.sqrt_mul ha, norm_mul]
  ring

/-- For a separating node, the theta series of a block-diagonal period
matrix is a Cauchy product, already at the finite-truncation level.
The infinite version requires absolutely summable Gaussian coefficients. -/
theorem finite_separating_theta_factor
    {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℂ) (v : κ → ℂ) :
    (∑ ij ∈ S.product T, u ij.1 * v ij.2) =
      (∑ i ∈ S, u i) * (∑ j ∈ T, v j) := by
  classical
  calc
    (∑ ij ∈ S.product T, u ij.1 * v ij.2) =
        ∑ i ∈ S, ∑ j ∈ T, u i * v j :=
      Finset.sum_product S T (fun ij : ι × κ => u ij.1 * v ij.2)
    _ = (∑ i ∈ S, u i) * (∑ j ∈ T, v j) :=
      (Finset.sum_mul_sum S T u v).symm

end ArithCoh.Jorgenson.ForwardThetaGaussian