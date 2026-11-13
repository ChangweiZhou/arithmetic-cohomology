module

public import RequestProject.Faltings.Calculus.DivisorZetaDyadicPoleFactor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Faltings 1984, §8, pp.421–422: the dyadic SHELL exponent gap.

For section rank N and norm-power exponent q=s*r*[K:Q], the contribution
from shell n is bounded by the product of two independently justified
geometric estimates:
  * at most A*exp(n*N*log 2) nonzero lattice points in shell n
    (Euclidean sphere-packing obligation);
  * each term is at most B*exp(-n*q*log 2)
    (minimum nonzero norm and positive q).

The resulting shell contribution is at most
  A*B*exp(-n*(q-N)*log 2).
This derives the critical q-N exponent algebraically and is the exact
input for the geometric-series pole factor in DyadicPoleFactor. No
global summability estimate, uniform bound, or desired zeta theorem
is assumed as a hypothesis. The packing and section-norm comparisons
must still be produced from the original curve.

Unlike the abstract heat/spectral zeta of other parts of the repo,
this concerns Faltings's original effective-divisor Dirichlet series.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Finite-shell comparison, with both inputs explicitly local
(count of lattice points and weight bound per point). -/
theorem divisorZeta_dyadic_shell_bound
    {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (n : ℕ) (N q A B : ℝ)
    (hB : 0 ≤ B)
    (hCount : (S.card : ℝ) ≤
      A * Real.exp ((n : ℝ) * N * Real.log 2))
    (hTerm : ∀ x ∈ S,
      w x ≤ B * Real.exp (-(n : ℝ) * q * Real.log 2)) :
    (∑ x ∈ S, w x) ≤
      (A * B) * Real.exp (-(n : ℝ) * (q - N) * Real.log 2) := by
  let X : ℝ := (n : ℝ) * N * Real.log 2
  let Y : ℝ := -(n : ℝ) * q * Real.log 2
  have hFactor : 0 ≤ B * Real.exp Y :=
    mul_nonneg hB (Real.exp_pos _).le
  calc
    (∑ x ∈ S, w x) ≤ ∑ _x ∈ S, B * Real.exp Y := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [Y] using hTerm x hx
    _ = (S.card : ℝ) * (B * Real.exp Y) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A * Real.exp X) * (B * Real.exp Y) := by
      exact mul_le_mul_of_nonneg_right (by simpa only [X] using hCount) hFactor
    _ = (A * B) * (Real.exp X * Real.exp Y) := by ring
    _ = (A * B) * Real.exp (X + Y) := by rw [Real.exp_add]
    _ = (A * B) *
        Real.exp (-(n : ℝ) * (q - N) * Real.log 2) := by
      congr 1
      dsimp [X, Y]
      ring

end ArithCoh.Faltings.Calculus
