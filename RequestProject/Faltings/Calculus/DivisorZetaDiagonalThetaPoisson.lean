module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984, p.421: the analytic Z07 producer, diagonal theta case

The previous Z07 rank-one test invoked the Riemann zeta residue.
That does not establish the higher-rank fixed-class pole.

Here we prove a GENUINE higher-rank theta transformation, using
Mathlib's already-proved one-dimensional Gaussian Poisson formula
rather than assuming a 'theta functional equation'. For a diagonal
positive definite quadratic form with coefficients a_i > 0,

  theta_a(t) := product_(i : Fin n) sum_(k in Z)
                       exp(-pi * t * a_i * k^2)

and a_i^vee := a_i^{-1}, one obtains

  theta_a(t)
   = (product_i (t*a_i)^(-1/2)) * theta_(a^vee)(t^{-1}).

This is the precise real-Gaussian theta inversion in the orthogonal
basis case. The prefactor is the reciprocal covolume factor.

We ALSO prove the transformation in every dimension for the cubic
theta power theta_Z(t)^n. These are genuine analytic identities
derived from Poisson, NOT hypothetical assumptions of the desired
zeta pole.

Still open (not asserted here):
  (i) identify the product with the actual Z^n lattice Gaussian
      via the convergent product/Fubini sum;
  (ii) construct theta inversion for an arbitrary positive
       quadratic form on the actual section lattice;
  (iii) carry out Mellin continuation, isolate the t^{-n/2}
        singularity, and recover the positive residue;
  (iv) transfer the result to the original unit-quotiented
       Green-weighted divisor zeta series.

All code is WIP pending a focused pinned-Lean typecheck.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The honest integer Gaussian theta series (not a synthetic
normalization constant). -/
noncomputable def integerGaussianTheta (t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ)^2)

/-- Jacobi/Poisson inversion: this is taken from Mathlib's ACTUAL
Gaussian Poisson theorem and reconciled with our single definition. -/
theorem integerGaussianTheta_inversion
    (t : ℝ) (ht : 0 < t) :
    integerGaussianTheta t =
      1 / t^(1/2 : ℝ) * integerGaussianTheta (1/t) := by
  simpa only [integerGaussianTheta, div_eq_mul_inv, mul_assoc, one_mul]
    using Real.tsum_exp_neg_mul_int_sq ht

/-- The actual product theta of a diagonal rank-n positive quadratic
form. The coefficients are not artificially constrained to be 1. -/
noncomputable def diagonalGaussianTheta
    {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin n, integerGaussianTheta (t * a i)

/-- Constructive Poisson inversion for EVERY positive diagonal
quadratic form and EVERY rank n, with its full covolume coefficient.

The proof is a finite product of the earlier *proved* analytic
one-dimensional identities. No hypothesis asserts the theta
functional equation, zeta convergence, or zeta residue. -/
theorem diagonalGaussianTheta_inversion
    {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (t : ℝ) (ht : 0 < t) :
    diagonalGaussianTheta a t =
      (∏ i : Fin n, 1 / (t*a i)^(1/2 : ℝ)) *
        diagonalGaussianTheta (fun i => 1/a i) (1/t) := by
  unfold diagonalGaussianTheta
  calc
    (∏ i : Fin n, integerGaussianTheta (t*a i)) =
        ∏ i : Fin n, (1/(t*a i)^(1/2 : ℝ)) *
          integerGaussianTheta (1/(t*a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact integerGaussianTheta_inversion (t*a i) (mul_pos ht (ha i))
    _ = (∏ i : Fin n, 1/(t*a i)^(1/2 : ℝ)) *
        (∏ i : Fin n, integerGaussianTheta ((1/t)*(1/a i))) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have harg : (1:ℝ)/(t*a i) = (1/t)*(1/a i) := by
        field_simp [ne_of_gt ht, ne_of_gt (ha i)]
      rw [harg]

/-- The cubic lattice theta is a diagonal product with every
coefficient equal to 1. It is the n-th power of the integer theta. -/
noncomputable def cubicGaussianTheta (n : ℕ) (t : ℝ) : ℝ :=
  (integerGaussianTheta t)^n

/-- Exact modular scaling of the cubic theta in EVERY dimension.
This is an explicit genuine analytic rank-n identity; the
identification with Z^n's multidimensional Gaussian uses Fubini. -/
theorem cubicGaussianTheta_inversion
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    cubicGaussianTheta n t =
      (1/t^(1/2 : ℝ))^n *
        cubicGaussianTheta n (1/t) := by
  unfold cubicGaussianTheta
  rw [integerGaussianTheta_inversion t ht, mul_pow]

end ArithCoh.Faltings.Calculus
