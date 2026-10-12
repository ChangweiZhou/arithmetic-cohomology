module

public import RequestProject.Archimedean.WentworthSignedHaarOperatorCoefficientSum
public import RequestProject.Archimedean.WentworthGeometricSignedHaarTransferOperator
public import Mathlib.Tactic.Omega

set_option autoImplicit false

/-!
# Fourier selection for the TRUE complete two-sided Haar rank-one sums

The original transfer operator and the new annulus diagonal both
use the SAME concrete positive/negative Fourier rank-one
projections on complex L²(S¹,dtheta/(2*pi)).

An exact coefficient of any such rank-two term selects ONLY the
one physical frequency m=|n|, with no spurious zero mode and
no missing negative frequency. The norm-convergent operator
sums can be evaluated termwise using the explicit continuous
operator-evaluation and coefficient maps from the preceding file.

This removes the final elementary operator-series Fourier
selection interface needed to compare the two true bounded
operator sums with the ORIGINAL compact-exterior geometric Q.

SOURCE ONLY; no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourierTransferOperator

/-- The TRUE two-sided projection of the complete Haar L² circle
selects exactly |n|=k+1. Both signs have unit multiplicity,
and the constant mode has no contribution. -/
theorem signedTwoModeProjector_coeff
    (k : ℕ) (f : H) (n : ℤ) :
    coeff (signedTwoModeProjector k f) n =
      if n.natAbs = k.succ then coeff f n else 0 := by
  rw [signedTwoModeProjector_apply, coeff_add,
      coeff_smul, coeff_smul, coeff_mode, coeff_mode]
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          simp
      | succ m =>
          by_cases h : k = m
          · subst k
            simp
          ·
            have hp : ((k.succ : ℕ) : ℤ) ≠ ((m.succ : ℕ) : ℤ) := by omega
            have hm : -((k.succ : ℕ) : ℤ) ≠ ((m.succ : ℕ) : ℤ) := by omega
            have hn : m.succ ≠ k.succ := by omega
            simp [hp, hm, hn]
  | negSucc m =>
      by_cases h : k = m
      · subst k
        simp
      ·
        have hp : ((k.succ : ℕ) : ℤ) ≠ Int.negSucc m := by omega
        have hm : -((k.succ : ℕ) : ℤ) ≠ Int.negSucc m := by omega
        have hn : m.succ ≠ k.succ := by omega
        simp [hp, hm, hn]

/-- Exact ORIGINAL complex signed-Haar coefficient of one
positive/negative transfer rank-two block. -/
theorem signedTwoModeTransfer_coeff
    (eps : ℝ) (k : ℕ) (f : H) (n : ℤ) :
    coeff (signedTwoModeTransfer eps k f) n =
      if n.natAbs = k.succ
        then (transferAbsWeight eps k : ℂ) * coeff f n
        else 0 := by
  rw [signedTwoModeTransfer, ContinuousLinearMap.smul_apply,
    coeff_smul, signedTwoModeProjector_coeff]
  split_ifs <;> simp

/-- The true extra-decay physical annulus diagonal block uses
the SAME signed Fourier support, multiplied by eps^(k+1). -/
theorem signedHaarAnnulusDiagonalTerm_coeff
    (eps : ℝ) (k : ℕ) (f : H) (n : ℤ) :
    coeff (signedHaarAnnulusDiagonalTerm eps k f) n =
      if n.natAbs = k.succ
        then ((eps^k.succ * transferAbsWeight eps k : ℝ) : ℂ) *
          coeff f n
        else 0 := by
  rw [signedHaarAnnulusDiagonalTerm,
    ContinuousLinearMap.smul_apply, coeff_smul,
    signedTwoModeTransfer_coeff]
  split_ifs <;> simp [mul_assoc]

/-- Any nonzero signed frequency n selects precisely the
single natural-number series index |n|-1. This does not
assume positivity of the integer n itself. -/
theorem signedHaar_tsum_unique_nonzero_mode
    (n : ℤ) (hn : n ≠ 0) (c : ℕ → ℂ) :
    (∑' k : ℕ, if n.natAbs = k.succ then c k else 0) =
      c (n.natAbs-1) := by
  have hnabs : 0 < n.natAbs := by
    have hz : n.natAbs ≠ 0 := by
      intro hzero
      apply hn
      exact (frequency_eq_zero n).mp (by
        change (n.natAbs : ℝ) = 0
        simp [hzero])
    omega
  have hSelect (k : ℕ) :
      (n.natAbs = k.succ) ↔ k = n.natAbs-1 := by omega
  simp_rw [hSelect]
  simp

/-- Complete original signed-Haar physical diagonal series has
EXACTLY the expected extra-decay Fourier weight for every
nonzero positive OR negative integer frequency. -/
theorem signedHaarAnnulusDiagonalTotal_coeff_nonzero
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : H) (n : ℤ) (hn : n ≠ 0) :
    coeff (signedHaarAnnulusDiagonalTotal eps f) n =
      ((eps^n.natAbs *
        transferAbsWeight eps (n.natAbs-1) : ℝ) : ℂ) *
        coeff f n := by
  rw [signedHaarAnnulusDiagonalTotal_coeff_tsum
    eps heps0 heps1 f n]
  calc
    _ = ∑' k : ℕ, if n.natAbs = k.succ
        then ((eps^k.succ * transferAbsWeight eps k : ℝ) : ℂ) *
           coeff f n else 0 := by
      apply tsum_congr
      intro k
      exact signedHaarAnnulusDiagonalTerm_coeff eps k f n
    _ = ((eps^(n.natAbs-1).succ *
      transferAbsWeight eps (n.natAbs-1) : ℝ) : ℂ) *
        coeff f n :=
      signedHaar_tsum_unique_nonzero_mode n hn _
    _ = _ := by
      have hpos : 0 < n.natAbs := by
        have hzero : n.natAbs ≠ 0 := by
          intro hz
          apply hn
          exact (frequency_eq_zero n).mp (by
            change (n.natAbs : ℝ) = 0
            simp [hz])
        omega
      rw [Nat.succ_pred_eq_of_pos hpos]

end ArithCoh.Archimedean.WentworthForward
end
