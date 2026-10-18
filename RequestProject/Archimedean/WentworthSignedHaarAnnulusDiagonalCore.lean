module

public import RequestProject.Archimedean.WentworthSignedHaarNuclearCore
public import RequestProject.Archimedean.WentworthFourierTransferTraceBound
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# The SECOND physical annulus term: genuine two-sided Haar rank-one series

The exact original geometric normal formula proved in
WentworthTruePhysicalSignedTransferCoefficient identifies

 Q_geom = [diagonal annulus A_epsilon] -
          [transfer B_epsilon o actual geometric E_R^{-1}]

mode by mode, with A's scalar coefficient equal to
epsilon^|n| times the ALREADY constructed signed Fourier
rank-one transfer weight B.

This file constructs A_epsilon as an ACTUAL bounded complex-linear
operator on the SAME two-sided complex probability-Haar L²:
  A_epsilon = sum_{m>=1}
      epsilon^m * w_epsilon(m)
       * [rankOne(e_{+m}) + rankOne(e_{-m})].

Unlike the previously constructed composed geometric T_epsilon,
A_epsilon does not involve outer continuation. Its literal
two-orientation rank-one norm mass is O(epsilon²), hence it is
one order smaller than the true composed transfer O(epsilon).

This is an operator construction and absolute norm-summability
proof; equality with the original geometric Q on the full Hilbert
space remains the next coefficientwise assembly. No determinant
or BFK formula is asserted.

SOURCE ONLY, no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourier
open ArithCoh.Archimedean.WentworthFourierTransferOperator
open InnerProductSpace

/-- ONE physical two-sided diagonal annulus correction term:
the original positive and negative signed Haar rank-one blocks,
with one ADDITIONAL factor eps^m beyond the transfer coefficient. -/
def signedHaarAnnulusDiagonalTerm
    (eps : ℝ) (n : ℕ) : H →L[ℂ] H :=
  (eps ^ n.succ : ℂ) • signedTwoModeTransfer eps n

/-- The n-th physical diagonal correction is literally the two
old signed rank-one Haar projections, not a new abstract
diagonal matrix or a positive-sector surrogate. -/
theorem signedHaarAnnulusDiagonalTerm_rankOne
    (eps : ℝ) (n : ℕ) :
    signedHaarAnnulusDiagonalTerm eps n =
      ((eps ^ n.succ * transferAbsWeight eps n : ℝ) : ℂ) •
        (rankOne ℂ (mode (n.succ : ℤ)) (mode (n.succ : ℤ)) +
         rankOne ℂ (mode (-(n.succ : ℤ))) (mode (-(n.succ : ℤ)))) := by
  unfold signedHaarAnnulusDiagonalTerm
    signedTwoModeTransfer signedTwoModeProjector
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- Pointwise norm bound for the ORIGINAL complex two-sided
physical diagonal rank-two summands. The earlier complete
two-sign mass includes both ±m. -/
theorem signedHaarAnnulusDiagonalTerm_norm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (n : ℕ) :
    ‖signedHaarAnnulusDiagonalTerm eps n‖ ≤
      eps * twoSidedTransferSymbolWeight eps n := by
  have hp : 0 ≤ eps ^ n.succ := pow_nonneg heps0 _
  have hWeight : 0 ≤ twoSidedTransferSymbolWeight eps n :=
    twoSidedTransferSymbolWeight_nonneg eps heps0 heps1 n
  have hPow : eps ^ n.succ ≤ eps :=
    radial_pow_succ_le eps heps0 heps1 n
  rw [signedHaarAnnulusDiagonalTerm, norm_smul,
    ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  calc
    eps^n.succ * ‖signedTwoModeTransfer eps n‖ ≤
      eps^n.succ * twoSidedTransferSymbolWeight eps n :=
      mul_le_mul_of_nonneg_left
        (signedTwoModeTransfer_norm_le eps heps0 heps1 n) hp
    _ ≤ eps * twoSidedTransferSymbolWeight eps n :=
      mul_le_mul_of_nonneg_right hPow hWeight

/-- Norm-summability of the literal physical annulus diagonal
series over all nonzero signed Fourier modes. -/
theorem signedHaarAnnulusDiagonalTerm_norm_summable
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ =>
      ‖signedHaarAnnulusDiagonalTerm eps n‖) :=
  Summable.of_nonneg_of_le
    (fun n => norm_nonneg _)
    (signedHaarAnnulusDiagonalTerm_norm_le eps heps0 heps1)
    ((twoSidedTransferSymbolWeight_summable
      eps heps0 heps1).mul_left eps)

/-- The entire diagonally weighted rank-one series has
TOTAL two-sign mass O(epsilon²), a full extra radial factor
relative to the old geometric transfer T_epsilon. -/
theorem signedHaarAnnulusDiagonalTerm_mass_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, ‖signedHaarAnnulusDiagonalTerm eps n‖) ≤
      4 * eps^2 / (1-eps)^3 := by
  have hBound :=
    (signedHaarAnnulusDiagonalTerm_norm_summable
      eps heps0 heps1).tsum_le_tsum
      (signedHaarAnnulusDiagonalTerm_norm_le eps heps0 heps1)
      ((twoSidedTransferSymbolWeight_summable
        eps heps0 heps1).mul_left eps)
  calc
    _ ≤ ∑' n : ℕ, eps * twoSidedTransferSymbolWeight eps n :=
      hBound
    _ = eps * (∑' n : ℕ, twoSidedTransferSymbolWeight eps n) := by
      rw [tsum_mul_left]
    _ ≤ eps * (4*eps/(1-eps)^3) :=
      mul_le_mul_of_nonneg_left
        (twoSidedTransferSymbolWeight_tsum_bound
          eps heps0 heps1).2 heps0
    _ = 4 * eps^2/(1-eps)^3 := by ring

/-- Actual bounded complex-linear two-sided annulus diagonal
correction on the ORIGINAL probability-Haar L² circle. -/
noncomputable def signedHaarAnnulusDiagonalTotal
    (eps : ℝ) : H →L[ℂ] H :=
  ∑' n : ℕ, signedHaarAnnulusDiagonalTerm eps n

/-- The genuine operator norm of the entire two-sided diagonal
annulus contribution has O(epsilon²) bound. -/
theorem signedHaarAnnulusDiagonalTotal_norm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    ‖signedHaarAnnulusDiagonalTotal eps‖ ≤
      4 * eps^2/(1-eps)^3 := by
  change ‖∑' n : ℕ, signedHaarAnnulusDiagonalTerm eps n‖ ≤ _
  calc
    _ ≤ ∑' n : ℕ, ‖signedHaarAnnulusDiagonalTerm eps n‖ :=
      norm_tsum_le_tsum_norm
        (signedHaarAnnulusDiagonalTerm_norm_summable
          eps heps0 heps1)
    _ ≤ 4 * eps^2/(1-eps)^3 :=
      signedHaarAnnulusDiagonalTerm_mass_le eps heps0 heps1

end ArithCoh.Archimedean.WentworthForward
end
