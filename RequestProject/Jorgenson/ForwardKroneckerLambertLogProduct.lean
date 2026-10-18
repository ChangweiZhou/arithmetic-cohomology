module

public import RequestProject.Jorgenson.ForwardDedekindEtaLogProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

/-!
# Real Kronecker Lambert series versus the genuine logarithmic q-product

This is the missing **real Lambert-log identity** in the square
Kronecker limit, proved from Mathlib's actual log power series,
a concrete nonnegative product-geometric majorant and Fubini
for a summable two-dimensional series.

For 0<q<1 the theorem identifies:
    sum_{k>=1} q^k / [k*(1-q^k)]
  = -sum_{m>=1} log(1-q^m).

No eta value or finite-part equality is an input. The separate
ForwardDedekindEtaLogProduct relates the right-hand series to
the genuine modular Dedekind eta product at q=exp(-2*pi).
No Lean compilation or kernel audit was run; source-level candidate.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

def kroneckerLogDoubleTerm (q : ℝ) (m k : ℕ) : ℝ :=
  q ^ ((m + 1) * (k + 1)) / (k + 1 : ℕ)

theorem kroneckerLogDoubleTerm_nonneg (q : ℝ) (hq : 0 ≤ q) (m k : ℕ) :
    0 ≤ kroneckerLogDoubleTerm q m k := by
  unfold kroneckerLogDoubleTerm
  positivity

/-- Genuine q-geometric domination of the doubly indexed logarithmic
coefficients: |q^((m+1)(k+1))/(k+1)| <= q^(m+1)*q^k. -/
theorem kroneckerLogDoubleTerm_le_geometric
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m k : ℕ) :
    kroneckerLogDoubleTerm q m k ≤ q ^ (m + 1) * q ^ k := by
  have hn : m + 1 + k ≤ (m + 1) * (k + 1) := by
    nlinarith [Nat.zero_le (m * k)]
  have hpow : q ^ ((m + 1) * (k + 1)) ≤ q ^ (m + 1 + k) :=
    pow_le_pow_of_le_one hq0 hq1 hn
  have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hk0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hdiv : q ^ ((m + 1) * (k + 1)) / (k + 1 : ℕ) ≤
      q ^ ((m + 1) * (k + 1)) := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [mul_nonneg (pow_nonneg hq0 ((m + 1) * (k + 1)))
      (sub_nonneg.mpr hk)]
  calc
    kroneckerLogDoubleTerm q m k ≤ q ^ ((m + 1) * (k + 1)) := hdiv
    _ ≤ q ^ (m + 1 + k) := hpow
    _ = q ^ (m + 1) * q ^ k := pow_add q (m + 1) k

theorem kroneckerLogDoubleTerm_summable
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun p : ℕ × ℕ =>
      kroneckerLogDoubleTerm q p.1 p.2) := by
  have hgeom : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq0.le hq1
  have hshift : Summable (fun n : ℕ => q ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hgeom
  have hproduct : Summable (fun p : ℕ × ℕ =>
      q ^ (p.1 + 1) * q ^ p.2) :=
    hshift.mul_of_nonneg hgeom
      (fun n => pow_nonneg hq0.le _)
      (fun n => pow_nonneg hq0.le _)
  apply Summable.of_nonneg_of_le
    (fun p => kroneckerLogDoubleTerm_nonneg q hq0.le p.1 p.2)
    (fun p => kroneckerLogDoubleTerm_le_geometric
      q hq0.le hq1.le p.1 p.2)
    hproduct

/-- At a fixed q-positive row, the actual Real.log(1-q^(m+1))
is its real, absolutely convergent power series, not an input scalar. -/
theorem kroneckerLogRow_hasSum (q : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (m : ℕ) :
    HasSum (fun k : ℕ => kroneckerLogDoubleTerm q m k)
      (-Real.log (1 - q ^ (m + 1))) := by
  have hqPow0 : 0 ≤ q ^ (m + 1) := pow_nonneg hq0.le _
  have hqPow1 : q ^ (m + 1) < 1 := by
    exact (pow_le_of_le_one hq0.le hq1.le (by omega)).trans_lt hq1
  have hqAbs : |q ^ (m + 1)| < 1 := by
    rwa [abs_of_nonneg hqPow0]
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hqAbs
  simpa only [kroneckerLogDoubleTerm, pow_mul, Nat.cast_add, Nat.cast_one] using h

/-- The column is a real geometric series, with the same positive
integer denominators as the Lambert series. -/
theorem kroneckerLogColumn_eq (q : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (k : ℕ) :
    (∑' m : ℕ, kroneckerLogDoubleTerm q m k) =
      q ^ (k + 1) / ((k + 1 : ℕ) * (1 - q ^ (k + 1))) := by
  let r : ℝ := q ^ (k + 1)
  have hr0 : 0 ≤ r := pow_nonneg hq0.le _
  have hr1 : r < 1 :=
    (pow_le_of_le_one hq0.le hq1.le (by omega)).trans_lt hq1
  calc
    (∑' m : ℕ, kroneckerLogDoubleTerm q m k) =
        ∑' m : ℕ, r ^ (m + 1) / (k + 1 : ℕ) := by
      apply tsum_congr
      intro m
      unfold kroneckerLogDoubleTerm r
      rw [mul_comm (m + 1) (k + 1), pow_mul]
    _ = (∑' m : ℕ, r ^ (m + 1)) / (k + 1 : ℕ) := by
      rw [tsum_div_const]
    _ = r * (1 - r)⁻¹ / (k + 1 : ℕ) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
      ring
    _ = _ := by
      dsimp [r]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- **The real Lambert/q-log interchange**, with both convergence
and equality supplied by the two-dimensional geometric majorant.
No unproved eta/Kronecker result is assumed. -/
theorem kroneckerLambert_eq_negativeLogProduct
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' k : ℕ,
      q ^ (k + 1) / ((k + 1 : ℕ) * (1 - q ^ (k + 1)))) =
    (∑' m : ℕ, -Real.log (1 - q ^ (m + 1))) := by
  have hs := kroneckerLogDoubleTerm_summable q hq0 hq1
  have hcolumns :
      (∑' k : ℕ, ∑' m : ℕ, kroneckerLogDoubleTerm q m k) =
      (∑' k : ℕ,
        q ^ (k + 1) / ((k + 1 : ℕ) * (1 - q ^ (k + 1)))) := by
    apply tsum_congr
    intro k
    exact kroneckerLogColumn_eq q hq0 hq1 k
  have hrows :
      (∑' m : ℕ, ∑' k : ℕ, kroneckerLogDoubleTerm q m k) =
      (∑' m : ℕ, -Real.log (1 - q ^ (m + 1))) := by
    apply tsum_congr
    intro m
    exact (kroneckerLogRow_hasSum q hq0 hq1 m).tsum_eq
  calc
    _ = ∑' k : ℕ, ∑' m : ℕ, kroneckerLogDoubleTerm q m k :=
      hcolumns.symm
    _ = ∑' p : ℕ × ℕ, kroneckerLogDoubleTerm q p.2 p.1 := by
      exact (hs.prod_symm).tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, kroneckerLogDoubleTerm q p.1 p.2 := by
      exact ((Equiv.prodComm ℕ ℕ).tsum_eq
        (fun p : ℕ × ℕ => kroneckerLogDoubleTerm q p.2 p.1)).symm
    _ = ∑' m : ℕ, ∑' k : ℕ, kroneckerLogDoubleTerm q m k :=
      hs.tsum_prod
    _ = _ := hrows

end ArithCoh.Jorgenson.ForwardKronecker
