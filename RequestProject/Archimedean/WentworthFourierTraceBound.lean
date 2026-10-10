module

public import RequestProject.Archimedean.WentworthFourierJump
public import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Wentworth 2008 §3: summability of the genuine annular Fourier symbol

For the universal annulus model, the positive Fourier mode n contributes
  n(1+r^n)/(1-r^n),  where r=eps^2, 0 <= r < 1.
The real-valued correction to the limiting symbol |n| is
  2 n r^n/(1-r^n).
Each positive mode occurs twice, at +n and -n. Thus its total diagonal
singular-value contribution is 4 n r^n/(1-r^n).

We prove absolute summability and a quantitative O(r) upper bound for this
*diagonal annulus operator*. Mathlib already proves convergence of
sum n*r^n/(1-r^n), which we reuse verbatim rather than reconstructing.

This does NOT assert that the actual exterior Dirichlet-to-Neumann operator
equals the annulus universal operator modulo this diagonal correction:
the real operator also involves the harmonic-extension transfer term.
Nor does it construct a BFK gluing or a zeta determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourier

private theorem radial_norm_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖r‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1

/-- For any n >= 1, the annular contraction r^n is at most r. -/
theorem radial_pow_succ_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    r ^ n.succ ≤ r := by
  calc
    r ^ n.succ = r ^ n * r := pow_succ r n
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) hr0
    _ = r := one_mul r

theorem radial_pow_succ_lt_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    r ^ n.succ < 1 :=
  (radial_pow_succ_le r hr0 hr1 n).trans_lt hr1

/-- Both Fourier signs +n and -n contribute to this correction.
Index n=0 represents the *positive Fourier frequency* n+1. -/
def twoSidedAnnulusCorrection (r : ℝ) (n : ℕ) : ℝ :=
  2 * (annulusUniversalMultiplier (n.succ : ℝ) (r ^ n.succ) - (n.succ : ℝ))

/-- The exact singular-value weight (two orientations, each correction 2*n*q/(1-q)). -/
theorem twoSidedAnnulusCorrection_eq (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    twoSidedAnnulusCorrection r n =
      4 * (n.succ : ℝ) * r ^ n.succ / (1 - r ^ n.succ) := by
  rw [twoSidedAnnulusCorrection,
    annulusUniversalMultiplier_error (n.succ : ℝ) (r ^ n.succ)
      (radial_pow_succ_lt_one r hr0 hr1 n)]
  ring

theorem twoSidedAnnulusCorrection_nonneg (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ twoSidedAnnulusCorrection r n := by
  rw [twoSidedAnnulusCorrection_eq r hr0 hr1 n]
  exact div_nonneg (by positivity) (le_of_lt (sub_pos.mpr
    (radial_pow_succ_lt_one r hr0 hr1 n)))

/-- The diagonal two-sided correction is absolutely summable (trace-norm
summability for the *explicit* Fourier diagonal symbol), without claiming
the geometric Neumann jump operator has this spectrum. -/
theorem twoSidedAnnulusCorrection_summable (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (twoSidedAnnulusCorrection r) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (1 : ℕ) * r ^ n / (1 - r ^ n)) :=
    summable_norm_pow_mul_geometric_div_one_sub 1 (radial_norm_lt_one hr0 hr1)
  have hsShift : Summable
      (fun n : ℕ => (n.succ : ℝ) * r ^ n.succ / (1 - r ^ n.succ)) := by
    simpa only [pow_one, Nat.succ_eq_add_one] using
      ((summable_nat_add_iff 1).mpr hs)
  have hs4 := hsShift.mul_left (4 : ℝ)
  have hEq : (fun n : ℕ => twoSidedAnnulusCorrection r n) =
      (fun n : ℕ => 4 * ((n.succ : ℝ) * r ^ n.succ / (1 - r ^ n.succ))) := by
    funext n
    rw [twoSidedAnnulusCorrection_eq r hr0 hr1 n]
    ring
  change Summable (fun n : ℕ => twoSidedAnnulusCorrection r n)
  rw [hEq]
  exact hs4

/-- A pointwise majorant by the elementary differentiated geometric series. -/
theorem twoSidedAnnulusCorrection_le_geometric (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    twoSidedAnnulusCorrection r n ≤
      (4 / (1 - r)) * ((n.succ : ℝ) * r ^ n.succ) := by
  have hq := radial_pow_succ_le r hr0 hr1 n
  have hq1 := radial_pow_succ_lt_one r hr0 hr1 n
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have hdq : 0 < 1 - r ^ n.succ := sub_pos.mpr hq1
  have hnum : 0 ≤ 4 * (n.succ : ℝ) * r ^ n.succ := by positivity
  have hkey :
      (4 * (n.succ : ℝ) * r ^ n.succ) / (1 - r ^ n.succ) ≤
        (4 * (n.succ : ℝ) * r ^ n.succ) / (1 - r) := by
    apply (div_le_div_iff₀ hdq hd).2
    have hp := mul_nonneg hnum (sub_nonneg.mpr hq)
    nlinarith [hp]
  rw [twoSidedAnnulusCorrection_eq r hr0 hr1 n]
  calc
    _ ≤ (4 * (n.succ : ℝ) * r ^ n.succ) / (1 - r) := hkey
    _ = (4 / (1 - r)) * ((n.succ : ℝ) * r ^ n.succ) := by ring

/-- The total two-sided Fourier correction is bounded by 4r/(1-r)^3;
in particular the *diagonal symbol's trace norm* is O(r) as r→0. -/
theorem twoSidedAnnulusCorrection_tsum_le (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, twoSidedAnnulusCorrection r n) ≤ 4 * r / (1 - r) ^ 3 := by
  have hnorm := radial_norm_lt_one hr0 hr1
  have hbase : Summable (fun n : ℕ => (n : ℝ) * r ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hShift : Summable (fun n : ℕ => (n.succ : ℝ) * r ^ n.succ) := by
    simpa only [Nat.succ_eq_add_one] using ((summable_nat_add_iff 1).mpr hbase)
  have hUpper := hShift.mul_left (4 / (1 - r))
  have hCmp := (twoSidedAnnulusCorrection_summable r hr0 hr1).tsum_le_tsum
    (twoSidedAnnulusCorrection_le_geometric r hr0 hr1) hUpper
  have hShiftSum :
      (∑' n : ℕ, (n.succ : ℝ) * r ^ n.succ) = r / (1 - r) ^ 2 := by
    have hzero := hbase.tsum_eq_zero_add
    have hrewrite :
        (∑' n : ℕ, (n.succ : ℝ) * r ^ n.succ) =
          (∑' n : ℕ, (n : ℝ) * r ^ n) := by
      simpa using hzero.symm
    rw [hrewrite, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  calc
    (∑' n : ℕ, twoSidedAnnulusCorrection r n) ≤
        ∑' n : ℕ, (4 / (1 - r)) * ((n.succ : ℝ) * r ^ n.succ) := hCmp
    _ = (4 / (1 - r)) * (∑' n : ℕ, (n.succ : ℝ) * r ^ n.succ) := by
      rw [tsum_mul_left]
    _ = (4 / (1 - r)) * (r / (1 - r) ^ 2) := by rw [hShiftSum]
    _ = 4 * r / (1 - r) ^ 3 := by
      have hden : (1 - r) ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
      field_simp [hden]

theorem twoSidedAnnulusCorrection_tsum_nonneg (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ ∑' n : ℕ, twoSidedAnnulusCorrection r n :=
  tsum_nonneg (twoSidedAnnulusCorrection_nonneg r hr0 hr1)

end ArithCoh.Archimedean.WentworthFourier

end
