module

public import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalRowSplit
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Original square Epstein lattice: derive, do not assume, summability

For s>1, the literal integer-pair kernel is summable over ℤ×ℤ.
The proof does not assume a special value or an analytic continuation:

1. A fixed integer row is dominated on positive n by
   (1/(n+1))^s, an actual convergent real p-series.
2. The positive m-row has the PREVIOUSLY CONSTRUCTED decomposition
   R_m(s) + 2*integral_(ℝ) (m²+x²)^(-s) dx.
3. The R_m part is summable by the genuine monotone sum/integral
   majorant m^(-3/2). The continuum part is m^(1-2s) times
   the actual gamma factor and is summable since s>1.
4. Evenness extends the row sums to negative m, and Mathlib's
   nonnegative product-series Fubini theorem gives total
   summability.

Thus this file discharges the summability hypothesis of
originalSquareEpsteinSeries_eq_realRows from an actual producer.
NO Lean compilation or kernel audit; source-level draft.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardKronecker

/-- The original reciprocal-power kernel is pointwise nonnegative. -/
theorem originalSquareEpsteinKernel_nonneg (s : ℝ) (p : ℤ × ℤ) :
    0 ≤ originalSquareEpsteinKernel s p := by
  unfold originalSquareEpsteinKernel
  exact Real.rpow_nonneg (one_div_nonneg.mpr
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) _

/-- Every positive integer n has enough quadratic growth for a
single p-series majorant independent of the other integer index m.
This is the exact original kernel, not a surrogate series. -/
theorem originalSquareEpsteinKernel_positiveSecond_le (s : ℝ)
    (hs : 0 ≤ s) (m : ℤ) (n : ℕ) :
    originalSquareEpsteinKernel s (m,((n : ℤ) + 1)) ≤
      (1 / ((n : ℝ) + 1)) ^ s := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; positivity
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hq : a ≤ a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hd : a ≤ (m : ℝ) ^ 2 + a ^ 2 :=
    hq.trans (le_add_of_nonneg_left (sq_nonneg (m : ℝ)))
  have hr : 1 / ((m : ℝ) ^ 2 + a ^ 2) ≤ 1 / a :=
    one_div_le_one_div_of_le ha0 hd
  have hbase : 0 ≤ 1 / ((m : ℝ) ^ 2 + a ^ 2) := by positivity
  have hp := Real.rpow_le_rpow hbase hr hs
  simpa only [originalSquareEpsteinKernel, Int.cast_add,
    Int.cast_natCast, Int.cast_one, a] using hp

/-- An actual summable real p-series on positive row indices. -/
theorem originalSquareEpstein_positiveAxis_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ s) := by
  have h := (Real.summable_one_div_nat_add_rpow (1 : ℝ) s).mpr hs
  convert h using 1
  ext n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  simp only [one_div, Real.inv_rpow (by positivity : 0 ≤ (n : ℝ) + 1)]

/-- ALL original integer rows, including m=0 and m<0, are summable.
This requires no separate analytic row-convergence assumption. -/
theorem originalSquareEpsteinKernel_row_summable (s : ℝ) (hs : 1 < s)
    (m : ℤ) :
    Summable (fun n : ℤ => originalSquareEpsteinKernel s (m,n)) := by
  have hpositive :
      Summable (fun n : ℕ =>
        originalSquareEpsteinKernel s (m,((n : ℤ) + 1))) := by
    apply Summable.of_nonneg_of_le
      (fun n => originalSquareEpsteinKernel_nonneg s _)
      (fun n => originalSquareEpsteinKernel_positiveSecond_le
        s (by linarith) m n)
      (originalSquareEpstein_positiveAxis_summable s hs)
  have hnegative :
      Summable (fun n : ℕ =>
        originalSquareEpsteinKernel s (m,-((n : ℤ) + 1))) := by
    simpa only [originalSquareEpsteinKernel_even_second] using hpositive
  exact Summable.of_add_one_of_neg_add_one hpositive hnegative

/-- The continuum integrals over positive m are summable from the
actual Gamma/Gaussian scaling and the shifted p-series at 2s-1. -/
theorem originalSquareEpstein_integralRows_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ =>
      ∫ x : ℝ in Ioi 0, actualRealRowKernel ((n : ℝ) + 1) s x) := by
  have hp : 1 < 2 * s - 1 := by linarith
  have hbase : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ (1 - 2 * s)) := by
    have h := (Real.summable_one_div_nat_add_rpow
      (1 : ℝ) (2 * s - 1)).mpr hp
    convert h using 1
    ext n
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    rw [show 1 - 2 * s = -(2 * s - 1) by ring,
      Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
    rfl
  have hfull : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ (1 - 2 * s) *
        (rowGammaFactor s / 2)) := hbase.mul_right _
  have heq (n : ℕ) :
      (∫ x : ℝ in Ioi 0,
        actualRealRowKernel ((n : ℝ) + 1) s x) =
        ((n : ℝ) + 1) ^ (1 - 2 * s) *
          (rowGammaFactor s / 2) / 2 := by
    have hf := actualRealRowKernel_integral_gammaFactor
      ((n : ℝ) + 1) s (by positivity) (by linarith)
    have heven : (fun x : ℝ =>
        actualRealRowKernel ((n : ℝ) + 1) s x).Even := by
      intro x
      simp [actualRealRowKernel]
    have hInt : Integrable
        (actualRealRowKernel ((n : ℝ) + 1) s) :=
      actualRealRowKernel_integrable ((n : ℝ) + 1) s
        (by positivity) (by linarith)
    have hhalf : 2 * (∫ x : ℝ in Ioi 0,
        actualRealRowKernel ((n : ℝ) + 1) s x) =
        ∫ x : ℝ, actualRealRowKernel ((n : ℝ) + 1) s x := by
      have hneg : (∫ x : ℝ in Iic 0,
          actualRealRowKernel ((n : ℝ) + 1) s x) =
          ∫ x : ℝ in Ioi 0,
            actualRealRowKernel ((n : ℝ) + 1) s x := by
        calc
          _ = ∫ x : ℝ in Ioi 0,
                actualRealRowKernel ((n : ℝ) + 1) s (-x) := by
              exact (integral_comp_neg_Ioi 0 _).symm
          _ = _ := setIntegral_congr_fun measurableSet_Ioi
            (fun x hx => heven x)
      rw [← integral_add_compl (s := Ioi 0) (by simp) hInt,
        compl_Ioi, hneg]
      ring
    rw [← hf] at hhalf
    exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hhalf
  have hhalf : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) ^ (1 - 2 * s) *
        (rowGammaFactor s / 2) / 2) := hfull.div_const 2
  simpa only [heq] using hhalf

/-- Outer positive m rows of the original lattice are summable,
as the SUM of two separately proved summable genuine objects. -/
theorem originalSquareEpstein_positiveRows_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalSquareEpsteinKernel s (((m : ℤ) + 1),n)) := by
  have hR := actualRealRowResidual_summable s (by linarith : (3 : ℝ) / 4 ≤ s)
  have hI := (originalSquareEpstein_integralRows_summable s hs).mul_left 2
  have hsum := hR.add hI
  have hrow (m : ℕ) :
      (∑' n : ℤ,
        originalSquareEpsteinKernel s (((m : ℤ) + 1),n)) =
      actualRealRowResidual ((m : ℝ) + 1) s +
        2 * (∫ x : ℝ in Ioi 0,
          actualRealRowKernel ((m : ℝ) + 1) s x) := by
    have h := tsum_int_even_zero_add_two_positive
      (fun n : ℤ =>
        originalSquareEpsteinKernel s (((m : ℤ) + 1),n))
      (originalSquareEpsteinKernel_row_summable s hs ((m : ℤ) + 1))
      (fun n => originalSquareEpsteinKernel_even_second s _ n)
    rw [h]
    exact originalSquareEpstein_positive_row_eq_residual s m
  simpa only [hrow] using hsum

/-- REAL ORIGINAL TWO-DIMENSIONAL SQUARE EPSTEIN SUMMABILITY.
The former hsum premise in the lattice split is now supplied by this
independent derived producer, with no determinant or eta input. -/
theorem originalSquareEpsteinKernel_summable (s : ℝ) (hs : 1 < s) :
    Summable (originalSquareEpsteinKernel s) := by
  have hpositive := originalSquareEpstein_positiveRows_summable s hs
  have hnegative : Summable (fun m : ℕ =>
      ∑' n : ℤ,
        originalSquareEpsteinKernel s (-((m : ℤ) + 1),n)) := by
    simpa only [originalSquareEpsteinKernel_even_first] using hpositive
  have hOuter : Summable (fun m : ℤ =>
      ∑' n : ℤ, originalSquareEpsteinKernel s (m,n)) :=
    Summable.of_add_one_of_neg_add_one hpositive hnegative
  exact (summable_prod_of_nonneg
    (fun p => originalSquareEpsteinKernel_nonneg s p)).mpr
    ⟨originalSquareEpsteinKernel_row_summable s hs, hOuter⟩

/-- Fully unconditional original square-lattice Fubini/row split on s>1.
The summability from the original integer kernel is **proved above**. -/
theorem originalSquareEpsteinSeries_eq_realRows_unconditional
    (s : ℝ) (hs : 1 < s) :
    originalSquareEpsteinSeries s =
      2 * (∑' n : ℕ,
        originalSquareEpsteinKernel s (0,((n : ℤ) + 1))) +
      2 * (∑' m : ℕ,
        actualRealRowResidual ((m : ℝ) + 1) s +
          2 * (∫ x : ℝ in Ioi 0,
            actualRealRowKernel ((m : ℝ) + 1) s x)) :=
  originalSquareEpsteinSeries_eq_realRows s
    (lt_trans zero_lt_one hs)
    (originalSquareEpsteinKernel_summable s hs)

end ArithCoh.Jorgenson.ForwardSquareEpstein
