module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSplitCore
public import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowSummabilityCore
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Actual summability of every original integer Epstein row, including positive, negative and zero transverse modes. No whole-lattice convergence is assumed or claimed. -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The original positive-m Fourier kernel is summable in
the FULL shifted integer index n for b>0 and s>1.
No false n-evenness is required. -/
theorem originalGeneralEpstein_positiveRow_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℕ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n)) := by
  have hr : 0 < (((m : ℝ)+1)*b) := mul_pos (by positivity) hb
  have h := originalRealIntegerShiftRow_summable_pos
    (((m : ℝ)+1)*b) s (-(((m : ℝ)+1)*a))
    hr (by linarith : 1/2 < s)
  convert h using 1
  ext n
  exact originalGeneralEpsteinKernel_positive_row a b s m n

/-- The original m=0 row is the SAME genuine square zero-row
kernel; its 1D p-series summability has been established earlier. -/
theorem originalGeneralEpstein_zeroRow_summable
    (a b s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℤ => originalGeneralEpsteinKernel a b s (0,n)) := by
  have h := originalSquareEpsteinKernel_row_summable s hs 0
  convert h using 1
  ext n
  simp [originalGeneralEpsteinKernel_zero_row,originalSquareEpsteinKernel]

/-- For negative m, summability comes by genuine simultaneous
negation and n->-n equivalence, not a fictitious m-even kernel. -/
theorem originalGeneralEpstein_negativeRow_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℕ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (-((m : ℤ)+1),n)) := by
  have hp := originalGeneralEpstein_positiveRow_summable
    a b s hb hs m
  have hn := hp.comp_injective (neg_injective : Function.Injective (fun n : ℤ => -n))
  convert hn using 1
  ext n
  have h := originalGeneralEpsteinKernel_simultaneous_even
    a b s ((m : ℤ)+1) (-n)
  simpa using h

/-- EVERY original integer row, including m=0 and both signs of
m, is absolutely summable with its literal n-shift retained. -/
theorem originalGeneralEpstein_allRows_summable
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) (m : ℤ) :
    Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (m,n)) := by
  cases m with
  | ofNat m =>
      cases m with
      | zero =>
          exact originalGeneralEpstein_zeroRow_summable a b s hs
      | succ m =>
          simpa only [Int.ofNat_eq_coe, Int.natCast_succ,
            Nat.cast_add, Nat.cast_one] using
            originalGeneralEpstein_positiveRow_summable a b s hb hs m
  | negSucc m =>
      simpa only [Int.negSucc_eq] using
        originalGeneralEpstein_negativeRow_summable a b s hb hs m

end ArithCoh.Jorgenson.ForwardElliptic
end
