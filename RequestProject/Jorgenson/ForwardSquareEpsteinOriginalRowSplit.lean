module

public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeEvenSplit
public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Original square Epstein kernel: exact lattice-to-real-row decomposition

This is NOT a new definition of the target Kronecker row expression.
The starting object is the literal reciprocal power of the Euclidean
integer quadratic form, indexed over the entire original ℤ² lattice,
including a separately controlled zero mode.

The result uses the true two-axis integer Fubini split, and the
PREVIOUSLY CONSTRUCTED real reciprocal-quadratic row residual.
The only analytic input to this intermediate algebraic lemma is
summability of the original lattice kernel; the next producer
must discharge it using actual Fourier spectral control.

No free Kronecker value, Riemann-zeta constant, or metric record.
Lean compilation is excluded: source-level proof candidate.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardKronecker

/-- Literal original Euclidean square-lattice Dirichlet kernel.
The real power of the zero quadratic form is zero for s>0. -/
def originalSquareEpsteinKernel (s : ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ^ s

/-- The genuine unrestricted square lattice sum, not the target row
formula or an artificially continued zeta function. -/
def originalSquareEpsteinSeries (s : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, originalSquareEpsteinKernel s p

theorem originalSquareEpsteinKernel_even_first (s : ℝ) (m n : ℤ) :
    originalSquareEpsteinKernel s (-m,n) =
      originalSquareEpsteinKernel s (m,n) := by
  simp [originalSquareEpsteinKernel]

theorem originalSquareEpsteinKernel_even_second (s : ℝ) (m n : ℤ) :
    originalSquareEpsteinKernel s (m,-n) =
      originalSquareEpsteinKernel s (m,n) := by
  simp [originalSquareEpsteinKernel]

theorem originalSquareEpsteinKernel_at_origin (s : ℝ) (hs : 0 < s) :
    originalSquareEpsteinKernel s (0,0) = 0 := by
  simp [originalSquareEpsteinKernel, Real.zero_rpow (ne_of_gt hs)]

/-- On each m>0 row this is the *same function* as the existing
genuine real Gamma/Gaussian/cotangent row, term by term. -/
theorem originalSquareEpsteinKernel_positive_row (s : ℝ)
    (m : ℕ) (n : ℤ) :
    originalSquareEpsteinKernel s (((m : ℤ) + 1),n) =
      actualRealRowKernel ((m : ℝ) + 1) s n := by
  simp only [originalSquareEpsteinKernel, actualRealRowKernel,
    Int.cast_add, Int.cast_natCast, Int.cast_one]

theorem originalSquareEpsteinKernel_zero_row (s : ℝ)
    (n : ℕ) :
    originalSquareEpsteinKernel s (0,((n : ℤ) + 1)) =
      (1 / (((n : ℝ) + 1) ^ 2)) ^ s := by
  simp [originalSquareEpsteinKernel]

/-- Exact equality of each original positive-frequency lattice row
and the **constructed** sum-minus-integral expression. -/
theorem originalSquareEpstein_positive_row_eq_residual (s : ℝ) (m : ℕ) :
    originalSquareEpsteinKernel s (((m : ℤ) + 1),0) +
      2 * (∑' n : ℕ,
        originalSquareEpsteinKernel s (((m : ℤ) + 1),((n : ℤ) + 1))) =
      actualRealRowResidual ((m : ℝ) + 1) s +
        2 * (∫ x : ℝ in Ioi 0,
          actualRealRowKernel ((m : ℝ) + 1) s x) := by
  rw [originalSquareEpsteinKernel_positive_row]
  simp_rw [originalSquareEpsteinKernel_positive_row]
  unfold actualRealRowResidual
  push_cast
  ring

/-- **Original-lattice reindexing**, with the zero mode kept explicit.
This is not a conditional endpoint about an eta constant; it is
a Fubini/symmetry identity for the genuine original quadratic kernel.
The summability input must be discharged from the actual spectrum. -/
theorem originalSquareEpsteinSeries_eq_realRows (s : ℝ) (hs : 0 < s)
    (hsum : Summable (originalSquareEpsteinKernel s)) :
    originalSquareEpsteinSeries s =
      2 * (∑' n : ℕ,
        originalSquareEpsteinKernel s (0,((n : ℤ) + 1))) +
      2 * (∑' m : ℕ,
        (actualRealRowResidual ((m : ℝ) + 1) s +
          2 * (∫ x : ℝ in Ioi 0,
            actualRealRowKernel ((m : ℝ) + 1) s x))) := by
  have h := tsum_int_pair_even_split
    (originalSquareEpsteinKernel s) hsum
    (originalSquareEpsteinKernel_even_first s)
    (originalSquareEpsteinKernel_even_second s)
  rw [originalSquareEpsteinSeries, h,
    originalSquareEpsteinKernel_at_origin s hs]
  simp only [zero_add]
  congr 1
  congr 1
  apply tsum_congr
  intro m
  exact originalSquareEpstein_positive_row_eq_residual s m

end ArithCoh.Jorgenson.ForwardSquareEpstein
