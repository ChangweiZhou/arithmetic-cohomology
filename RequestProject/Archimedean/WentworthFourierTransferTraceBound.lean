module

public import RequestProject.Archimedean.WentworthFourierTraceBound

/-!
# Wentworth 2008 Proposition 3.5: the second Fourier trace correction

The actual identity in the paper includes
    V (U^-_eps)^(-1) E_R(eps)^(-1).
For a positive Fourier frequency m, the diagonal Fourier factor
V (U^-_eps)^(-1) has absolute multiplier 2*m*eps^m/(1-eps^(2*m)).
Accounting for both signs, its diagonal singular-value mass is
    4*m*eps^m/(1-eps^(2*m)).

We prove this weight is bounded by the already-checked universal annular
correction at r=eps. This yields a convergent majorant bounded by
4*eps/(1-eps)^3, with no repeated geometric-series proof.

The geometric harmonic-extension factor E_R(eps)^(-1), its bounded operator
norm, and product trace norm are NOT constructed here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourier

/-- Two Fourier orientations for the absolute multiplier of V(U^-)⁻¹;
the frequency is m=n+1 and q=eps^m. -/
def twoSidedTransferSymbolWeight (eps : ℝ) (n : ℕ) : ℝ :=
  4 * (n.succ : ℝ) * eps ^ n.succ /
    (1 - (eps ^ n.succ) ^ 2)


/-- The annular contraction q satisfies q²≤q for 0≤eps<1. -/
theorem radial_pow_succ_sq_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    (eps ^ n.succ) ^ 2 ≤ eps ^ n.succ := by
  have hq0 : 0 ≤ eps ^ n.succ := pow_nonneg heps0 _
  have hq1 : eps ^ n.succ ≤ 1 :=
    (radial_pow_succ_le eps heps0 heps1 n).trans heps1.le
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]

/-- Literal scalar inverse of Wentworth's U^- Fourier multiplier.
This connects the positive annulus weight to the named Fourier data in §3. -/
theorem uMinus_inverse_reciprocal (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (uMinus q q⁻¹)⁻¹ = -(2 * q) / (1 - q ^ 2) := by
  have hqne : q ≠ 0 := ne_of_gt hq
  have hq2 : q ^ 2 < 1 := by
    have hp := mul_pos hq (sub_pos.mpr hq1)
    nlinarith
  have hden : 1 - q ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hq2)
  have hu : uMinus q q⁻¹ = -(1 - q ^ 2) / (2 * q) := by
    unfold uMinus
    field_simp [hqne]
    <;> ring
  rw [hu]
  field_simp [hqne, hden]
  <;> ring

/-- The two-sided transfer weight is exactly twice the absolute n-th
Fourier multiplier of V(U^-_eps)^(-1), for eps>0. -/
theorem twoSidedTransferSymbolWeight_eq_uMinus (eps : ℝ)
    (heps : 0 < eps) (heps1 : eps < 1) (n : ℕ) :
    twoSidedTransferSymbolWeight eps n =
      2 * |(n.succ : ℝ) / uMinus (eps ^ n.succ) (eps ^ n.succ)⁻¹| := by
  have hq : 0 < eps ^ n.succ := pow_pos heps _
  have hq1 := radial_pow_succ_lt_one eps heps.le heps1 n
  have hq2 := radial_pow_succ_sq_le eps heps.le heps1 n
  have hden : 0 < 1 - (eps ^ n.succ) ^ 2 := by linarith
  rw [div_eq_mul_inv, uMinus_inverse_reciprocal (eps ^ n.succ) hq hq1]
  have hnn : 0 ≤ (n.succ : ℝ) * (2 * eps ^ n.succ) /
      (1 - (eps ^ n.succ) ^ 2) := by positivity
  have hident :
      (n.succ : ℝ) * (-(2 * eps ^ n.succ) /
        (1 - (eps ^ n.succ) ^ 2)) =
      -((n.succ : ℝ) * (2 * eps ^ n.succ) /
        (1 - (eps ^ n.succ) ^ 2)) := by ring
  rw [hident, abs_neg, abs_of_nonneg hnn]
  unfold twoSidedTransferSymbolWeight
  ring

theorem twoSidedTransferSymbolWeight_nonneg (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    0 ≤ twoSidedTransferSymbolWeight eps n := by
  have hq1 := radial_pow_succ_lt_one eps heps0 heps1 n
  have hq2 := radial_pow_succ_sq_le eps heps0 heps1 n
  have hd : 0 < 1 - (eps ^ n.succ) ^ 2 := by linarith
  unfold twoSidedTransferSymbolWeight
  exact div_nonneg (by positivity) hd.le

/-- The transfer symbol's 1-q² denominator is at least 1-q.
Its two-sided coefficient is bounded by the universal annular weight. -/
theorem twoSidedTransferSymbolWeight_le_correction (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    twoSidedTransferSymbolWeight eps n ≤
      twoSidedAnnulusCorrection eps n := by
  have hq1 := radial_pow_succ_lt_one eps heps0 heps1 n
  have hq2 := radial_pow_succ_sq_le eps heps0 heps1 n
  have hd1 : 0 < 1 - eps ^ n.succ := sub_pos.mpr hq1
  have hd2 : 0 < 1 - (eps ^ n.succ) ^ 2 := by linarith
  have hn : 0 ≤ 4 * (n.succ : ℝ) * eps ^ n.succ := by positivity
  have hmain :
      (4 * (n.succ : ℝ) * eps ^ n.succ) / (1 - (eps ^ n.succ)^2) ≤
      (4 * (n.succ : ℝ) * eps ^ n.succ) / (1 - eps ^ n.succ) := by
    apply (div_le_div_iff₀ hd2 hd1).2
    have hp := mul_nonneg hn (sub_nonneg.mpr hq2)
    nlinarith [hp]
  rw [twoSidedAnnulusCorrection_eq eps heps0 heps1 n]
  exact hmain

theorem twoSidedTransferSymbolWeight_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (twoSidedTransferSymbolWeight eps) :=
  Summable.of_nonneg_of_le
    (twoSidedTransferSymbolWeight_nonneg eps heps0 heps1)
    (twoSidedTransferSymbolWeight_le_correction eps heps0 heps1)
    (twoSidedAnnulusCorrection_summable eps heps0 heps1)

/-- The explicit transfer Fourier factor is ℓ¹ and O(eps) as eps→0.
This is the scalar-series part, NOT the whole harmonic-extension product. -/
theorem twoSidedTransferSymbolWeight_tsum_bound (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    0 ≤ (∑' n : ℕ, twoSidedTransferSymbolWeight eps n) ∧
      (∑' n : ℕ, twoSidedTransferSymbolWeight eps n) ≤
        4 * eps / (1 - eps)^3 := by
  constructor
  · exact tsum_nonneg (twoSidedTransferSymbolWeight_nonneg eps heps0 heps1)
  · exact ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).tsum_le_tsum
      (twoSidedTransferSymbolWeight_le_correction eps heps0 heps1)
      (twoSidedAnnulusCorrection_summable eps heps0 heps1)).trans
        (twoSidedAnnulusCorrection_tsum_le eps heps0 heps1)

end ArithCoh.Archimedean.WentworthFourier

end
