module

public import RequestProject.Jorgenson.ForwardEllipticGeneralKroneckerRows
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The genuine complex-q Kronecker Lambert/logarithm identity

For EVERY q of norm strictly below one, prove directly from the actual
complex logarithm Taylor series, a positive geometric two-index
majorant, and absolute Fubini that

  sum_(k>=1) q^k/[k*(1-q^k)] = -sum_(m>=1) log(1-q^m).

The horizontal argument of q is retained: this is NOT the real,
positive-nome square-torus statement and no eta or spectral determinant
constant is supplied as a field. In particular the theorem applies to
q=exp(2*pi*i*(a+i*b)) for arbitrary real a and positive b.

There is no Lean compilation/CI in this development. It is a new
source-level proof candidate, not a certification of older files.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- The actual complex logarithm double series. The denominator
comes from the logarithm Taylor coefficient, not a target eta value. -/
def ellipticLogDoubleTerm (q : ℂ) (m k : ℕ) : ℂ :=
  q ^ ((m + 1) * (k + 1)) / ((k + 1 : ℕ) : ℂ)

/-- Uniform absolute bound. Unlike the real-q argument, cancellation
and positivity of complex terms are never assumed. -/
theorem ellipticLogDoubleTerm_norm_le (q : ℂ) (hq : ‖q‖ < 1)
    (m k : ℕ) :
    ‖ellipticLogDoubleTerm q m k‖ ≤
      ‖q‖ ^ (m + 1) * ‖q‖ ^ k := by
  have hr : 0 ≤ ‖q‖ := norm_nonneg _
  have hn : m + 1 + k ≤ (m + 1) * (k + 1) := by nlinarith [Nat.zero_le (m * k)]
  have hpow :
      ‖q‖ ^ ((m + 1) * (k + 1)) ≤ ‖q‖ ^ (m + 1 + k) :=
    pow_le_pow_of_le_one hr hq.le hn
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  calc
    ‖ellipticLogDoubleTerm q m k‖ =
        ‖q‖ ^ ((m + 1) * (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
      rw [ellipticLogDoubleTerm, norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ ‖q‖ ^ ((m + 1) * (k + 1)) :=
      div_le_self (pow_nonneg hr _) hk
    _ ≤ ‖q‖ ^ (m + 1 + k) := hpow
    _ = ‖q‖ ^ (m + 1) * ‖q‖ ^ k := pow_add ..

/-- Fubini is justified for the ORIGINAL non-real nome, using
absolute domination by a product of two real geometric series. -/
theorem ellipticLogDoubleTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ =>
      ellipticLogDoubleTerm q p.1 p.2) := by
  have hr : 0 ≤ ‖q‖ := norm_nonneg _
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one hr hq
  have hshift : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hgeom
  have hprod : Summable (fun p : ℕ × ℕ =>
      ‖q‖ ^ (p.1 + 1) * ‖q‖ ^ p.2) :=
    hshift.mul_of_nonneg hgeom
      (fun n => pow_nonneg hr _)
      (fun n => pow_nonneg hr _)
  have hnorm : Summable (fun p : ℕ × ℕ =>
      ‖ellipticLogDoubleTerm q p.1 p.2‖) :=
    Summable.of_nonneg_of_le
      (fun p => norm_nonneg _)
      (fun p => ellipticLogDoubleTerm_norm_le q hq p.1 p.2)
      hprod
  exact hnorm.of_norm

/-- Each actual complex row is the Taylor expansion of the
principal complex logarithm. The 0th Taylor term vanishes. -/
theorem ellipticLogRow_eq_neg_log (q : ℂ) (hq : ‖q‖ < 1)
    (m : ℕ) :
    (∑' k : ℕ, ellipticLogDoubleTerm q m k) =
      -Complex.log (1 - q ^ (m + 1)) := by
  have hz : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hTaylor := Complex.hasSum_taylorSeries_neg_log hz
  have hs := hTaylor.summable
  calc
    (∑' k : ℕ, ellipticLogDoubleTerm q m k) =
        ∑' k : ℕ, (q ^ (m + 1)) ^ (k + 1) /
          (((k + 1 : ℕ) : ℂ)) := by
      apply tsum_congr
      intro k
      simp only [ellipticLogDoubleTerm, pow_mul]
    _ = ∑' k : ℕ, (q ^ (m + 1)) ^ k / (k : ℂ) := by
      simpa only [pow_zero, Nat.cast_zero, div_zero, zero_add] using
        (hs.tsum_eq_zero_add).symm
    _ = -Complex.log (1 - q ^ (m + 1)) := hTaylor.tsum_eq

/-- Summing the other index gives the genuine complex Lambert
denominator; this is an equality of convergent complex series. -/
theorem ellipticLogColumn_eq_lambert (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) :
    (∑' m : ℕ, ellipticLogDoubleTerm q m k) =
      (q ^ (k + 1) / (1 - q ^ (k + 1))) /
        (((k + 1 : ℕ) : ℂ)) := by
  let z : ℂ := q ^ (k + 1)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  calc
    (∑' m : ℕ, ellipticLogDoubleTerm q m k) =
        ∑' m : ℕ, z ^ (m + 1) / (((k + 1 : ℕ) : ℂ)) := by
      apply tsum_congr
      intro m
      unfold ellipticLogDoubleTerm z
      rw [mul_comm (m + 1) (k + 1), pow_mul]
    _ = (∑' m : ℕ, z ^ (m + 1)) / (((k + 1 : ℕ) : ℂ)) := by
      rw [tsum_div_const]
    _ = (z * (1 - z)⁻¹) / (((k + 1 : ℕ) : ℂ)) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hz]
      ring
    _ = _ := by dsimp [z]; ring

/-- Actual NONREAL Lambert-to-log identity. Both orders of summation
refer to the same independently absolutely summable double series.
This is the phase-sensitive missing ingredient in the general-tau
Kronecker calculation. -/
theorem ellipticLambert_eq_negativeLogProduct (q : ℂ)
    (hq : ‖q‖ < 1) :
    (∑' k : ℕ,
      (q ^ (k + 1) / (1 - q ^ (k + 1))) /
        (((k + 1 : ℕ) : ℂ))) =
    (∑' m : ℕ, -Complex.log (1 - q ^ (m + 1))) := by
  have hs := ellipticLogDoubleTerm_summable q hq
  calc
    _ = ∑' k : ℕ, ∑' m : ℕ, ellipticLogDoubleTerm q m k := by
      apply tsum_congr
      intro k
      exact (ellipticLogColumn_eq_lambert q hq k).symm
    _ = ∑' p : ℕ × ℕ, ellipticLogDoubleTerm q p.2 p.1 :=
      (hs.prod_symm).tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, ellipticLogDoubleTerm q p.1 p.2 := by
      exact ((Equiv.prodComm ℕ ℕ).tsum_eq
        (fun p : ℕ × ℕ => ellipticLogDoubleTerm q p.2 p.1)).symm
    _ = ∑' m : ℕ, ∑' k : ℕ, ellipticLogDoubleTerm q m k :=
      hs.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro m
      exact ellipticLogRow_eq_neg_log q hq m

end ArithCoh.Jorgenson.ForwardElliptic
