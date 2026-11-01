module

public import RequestProject.Jorgenson.ForwardOriginalOuterRowMajorantsCore
public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinAllRowsCore
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Ring

/-! Actual original Epstein outer convergence and nonnegative-product Fubini for b>0 and s>1, using checked every-row summability and explicit residual/continuum estimates. -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker

/-- Summability of the actual **positive m** full integer rows
comes from a REAL correction plus an independently summable
Gamma/Gaussian continuum term, not from an assumed Epstein sum. -/
theorem originalGeneralEpstein_positiveOuter_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
  have hR := originalGeneralEpstein_residualRows_summable a b s hb hs
  have hI := originalGeneralEpstein_continuumRows_summable b s hb hs
  have hadd := hR.add hI
  convert hadd using 1
  ext m
  have hrow :
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) =
      originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
        (-(((m : ℝ)+1)*a)) := by
    unfold originalRealIntegerShiftRow
    apply tsum_congr
    intro n
    exact originalGeneralEpsteinKernel_positive_row a b s m n
  rw [hrow]
  simp only [originalIntegerSpectralRowResidual, originalPositiveFrequencyScale,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Negative m rows produce the SAME outer sums after the
simultaneous (m,n)->(-m,-n) symmetry and integer n reindexing. -/
theorem originalGeneralEpstein_negativeOuter_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) := by
  have hpos := originalGeneralEpstein_positiveOuter_summable a b s hb hs
  have heq (m : ℕ) :
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) =
      (∑' n : ℤ,
        originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
    calc
      _ = ∑' n : ℤ,
          originalGeneralEpsteinKernel a b s (((m : ℤ)+1),-n) := by
            apply tsum_congr
            intro n
            simpa using (originalGeneralEpsteinKernel_simultaneous_even
              a b s ((m : ℤ)+1) (-n))
      _ = _ := (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => originalGeneralEpsteinKernel a b s (((m : ℤ)+1), n))
  simpa only [heq] using hpos

/-- **Unconditional absolute Fubini** for the ORIGINAL non-square
Epstein Z² kernel, no summability, eta or Laurent input supplied
by the caller beyond the natural b>0 and s>1 parameters.
Both signs of the transverse frequency retain the correct
simultaneous parity rather than separate-axis evenness. -/
theorem originalGeneralEpsteinKernel_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    Summable (originalGeneralEpsteinKernel a b s) := by
  have hpos := originalGeneralEpstein_positiveOuter_summable a b s hb hs
  have hneg := originalGeneralEpstein_negativeOuter_summable a b s hb hs
  have houter : Summable (fun m : ℤ =>
      ∑' n : ℤ, originalGeneralEpsteinKernel a b s (m,n)) :=
    Summable.of_add_one_of_neg_add_one hpos hneg
  exact (summable_prod_of_nonneg
    (fun p => originalGeneralEpsteinKernel_nonneg a b s p)).mpr
    ⟨originalGeneralEpstein_allRows_summable a b s hb hs, houter⟩

/-- The former conditional original Epstein Z² Fubini split
is now an unconditional mathematical SOURCE theorem for real s>1. -/
theorem originalGeneralEpsteinSeries_row_split
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalGeneralEpsteinSeries a b s =
      2 * (∑' n : ℕ, (1 / (((n : ℝ)+1)^2))^s) +
      2 * (∑' m : ℕ,
        originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
          (-(((m : ℝ)+1)*a))) :=
  originalGeneralEpsteinSeries_row_split_of_summable
    a b s (lt_trans zero_lt_one hs)
    (originalGeneralEpsteinKernel_summable a b s hb hs)
end ArithCoh.Jorgenson.ForwardElliptic
end
