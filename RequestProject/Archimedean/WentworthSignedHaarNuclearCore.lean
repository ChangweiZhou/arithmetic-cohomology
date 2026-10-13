module

public import RequestProject.Archimedean.WentworthFourierTransferScalarWeight
public import RequestProject.Archimedean.WentworthCircleFourier
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Wentworth Proposition 3.5 — literal two-sided Haar Fourier nuclear factor

The existing transfer nuclear core used a SINGLE real positive-frequency
lp² sector. Here BOTH Fourier signs are represented in the ORIGINAL
complex probability-Haar circle Hilbert space H, with the constant mode
omitted exactly. This is a genuine series of operators on H, not a
numerical series subsequently called an operator.

For m=n+1 the real multiplier of EACH sign is
  2*m*eps^m/(1-eps^(2*m)).
The two rank-one projections are constructed from the actual Fourier
Hilbert basis, so their individual operator norms equal 1. Their
combined scalar norm mass is exactly the already established
twoSidedTransferSymbolWeight eps n = 4*m*eps^m/(1-eps^(2*m)).

Consequently the actual operator-valued series converges absolutely
in the Banach norm and has a nuclear rank-one presentation of total
mass at most 4*eps/(1-eps)^3. This is the WHOLE two-sided diagonal
factor V(U^-_eps)^(-1), not yet the geometric product with the
harmonic exterior inverse E_R(eps)^(-1).

No Schatten-1 ideal or geometric jump determinant is asserted.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourier
open ArithCoh.Archimedean.WentworthFourierTransferOperator
open InnerProductSpace

/-- The true positive and negative Haar Fourier rank-one projections,
at physical nonzero frequency n+1. The scalar coefficient remains
complex; both projections are complex-linear. -/
def signedTwoModeProjector (n : ℕ) : H →L[ℂ] H :=
  rankOne ℂ (mode (n.succ : ℤ)) (mode (n.succ : ℤ)) +
  rankOne ℂ (mode (-(n.succ : ℤ))) (mode (-(n.succ : ℤ)))

/-- The actual two-sided diagonal transfer block on Haar L².
The w_n multiplying the pair is the *one-sign* weight, not twice it. -/
def signedTwoModeTransfer (eps : ℝ) (n : ℕ) : H →L[ℂ] H :=
  (transferAbsWeight eps n : ℂ) • signedTwoModeProjector n

/-- Each genuine signed-mode block is controlled by precisely the
two-sided singular-value mass proved by the older Fourier trace bound. -/
theorem signedTwoModeTransfer_norm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    ‖signedTwoModeTransfer eps n‖ ≤
      twoSidedTransferSymbolWeight eps n := by
  have hw : 0 ≤ transferAbsWeight eps n :=
    transferAbsWeight_nonneg eps heps0 heps1 n
  have hmodeNorm (k : ℤ) : ‖mode k‖ = 1 :=
    fourierBasis.orthonormal.norm_eq_one k
  have hp : ‖rankOne ℂ (mode (n.succ : ℤ))
      (mode (n.succ : ℤ))‖ = 1 := by
    rw [norm_rankOne, hmodeNorm]
    simp
  have hm : ‖rankOne ℂ (mode (-(n.succ : ℤ)))
      (mode (-(n.succ : ℤ)))‖ = 1 := by
    rw [norm_rankOne, hmodeNorm]
    simp
  have hsum : ‖signedTwoModeProjector n‖ ≤ 2 := by
    calc
      ‖signedTwoModeProjector n‖ ≤
          ‖rankOne ℂ (mode (n.succ : ℤ)) (mode (n.succ : ℤ))‖ +
          ‖rankOne ℂ (mode (-(n.succ : ℤ)))
            (mode (-(n.succ : ℤ)))‖ := norm_add_le _ _
      _ = 2 := by rw [hp, hm]; norm_num
  have hnorm : ‖(transferAbsWeight eps n : ℂ)‖ =
      transferAbsWeight eps n := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have htwice : 2 * transferAbsWeight eps n =
      twoSidedTransferSymbolWeight eps n := by
    unfold transferAbsWeight
    ring
  calc
    ‖signedTwoModeTransfer eps n‖ =
        ‖(transferAbsWeight eps n : ℂ)‖ *
          ‖signedTwoModeProjector n‖ := norm_smul _ _
    _ = transferAbsWeight eps n * ‖signedTwoModeProjector n‖ := by
      rw [hnorm]
    _ ≤ transferAbsWeight eps n * 2 :=
      mul_le_mul_of_nonneg_left hsum hw
    _ = twoSidedTransferSymbolWeight eps n := by
      rw [mul_comm, htwice]

/-- The full signed-Haar actual operator series has finite total
operator norm, from an explicit summable numerical coefficient mass. -/
theorem signedTwoModeTransfer_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (signedTwoModeTransfer eps) :=
  Summable.of_norm_bounded
    (twoSidedTransferSymbolWeight_summable eps heps0 heps1)
    (signedTwoModeTransfer_norm_le eps heps0 heps1)

/-- Actual norm-summable rank-one presentation on the ORIGINAL
complex probability-Haar circle, with the exact two-sign multiplicity. -/
theorem signedTwoModeTransfer_norm_summable (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ => ‖signedTwoModeTransfer eps n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (signedTwoModeTransfer_norm_le eps heps0 heps1)
    (twoSidedTransferSymbolWeight_summable eps heps0 heps1)

/-- The total rank-one nuclear mass is O(eps); this is stronger
than mere operator-norm convergence of a bounded correction. -/
theorem signedTwoModeTransfer_total_norm_le (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ, ‖signedTwoModeTransfer eps n‖) ≤
      4 * eps / (1 - eps) ^ 3 := by
  exact ((signedTwoModeTransfer_norm_summable eps heps0 heps1).tsum_le_tsum
    (signedTwoModeTransfer_norm_le eps heps0 heps1)
    (twoSidedTransferSymbolWeight_summable eps heps0 heps1)).trans
      (twoSidedTransferSymbolWeight_tsum_bound eps heps0 heps1).2

/-- Each signed projection acts on exactly its two physical
nonzero Fourier coefficients, not on an auxiliary positive lp² sector. -/
theorem signedTwoModeProjector_apply (n : ℕ) (f : H) :
    signedTwoModeProjector n f =
      coeff f (n.succ : ℤ) • mode (n.succ : ℤ) +
      coeff f (-(n.succ : ℤ)) • mode (-(n.succ : ℤ)) := by
  have hcoef (k : ℤ) : inner ℂ (mode k) f = coeff f k := by
    exact (HilbertBasis.repr_apply_apply fourierBasis f k).symm
  simp only [signedTwoModeProjector, ContinuousLinearMap.add_apply,
    rankOne_apply, hcoef]

end ArithCoh.Archimedean.WentworthForward
end
