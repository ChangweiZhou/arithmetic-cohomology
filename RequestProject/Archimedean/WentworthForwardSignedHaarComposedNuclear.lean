module

public import RequestProject.Archimedean.WentworthForwardSignedHaarNuclear
public import Mathlib.Analysis.Normed.Operator.Basic

set_option autoImplicit false

/-!
# Wentworth Proposition 3.5: trace-nuclear Fourier transfer AFTER extension

The original formula on the mean-zero circle contains
   V (U^-_eps)^(-1) E_R(eps)^(-1),
not just the diagonal V(U^-_eps)^(-1).

The preceding producer constructed the diagonal factor as an ACTUAL
norm-summable sum of two-sign Haar rank-one operators, with total
rank-one mass <= 4 eps/(1-eps)^3.

This file now proves that composing ALL of those TRUE rank-one
terms with a bounded right factor E preserves operator summability
and has total mass at most
    ‖E‖ 4 eps/(1-eps)^3.

In particular, if the geometric E_R(eps)^(-1) is constructed on the
same full Haar space with uniform operator bound M, the full
Proposition 3.5 transfer correction has nuclear mass O(eps).

We do not misidentify the previously constructed one-sector REAL
Green inverse with the actual complex two-sided geometric E_R inverse.
That identification remains a separate major geometric step.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourier

/-- An actual two-sided Fourier rank-two summand composed with an
independent bounded right factor. The factor E is not assumed
to be diagonal or to commute with Fourier projections. -/
def signedHaarTransferComposed
    (eps : ℝ) (E : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (signedTwoModeTransfer eps n).comp E

/-- Norm estimate without any commutativity of E and the
frequency projections. This is essential for geometric E_R^-1. -/
theorem signedHaarTransferComposed_norm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) (n : ℕ) :
    ‖signedHaarTransferComposed eps E n‖ ≤
      ‖E‖ * twoSidedTransferSymbolWeight eps n := by
  have hw : 0 ≤ twoSidedTransferSymbolWeight eps n :=
    twoSidedTransferSymbolWeight_nonneg eps heps0 heps1 n
  unfold signedHaarTransferComposed
  calc
    ‖(signedTwoModeTransfer eps n).comp E‖ ≤
        ‖signedTwoModeTransfer eps n‖ * ‖E‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ twoSidedTransferSymbolWeight eps n * ‖E‖ :=
      mul_le_mul_of_nonneg_right
        (signedTwoModeTransfer_norm_le eps heps0 heps1 n)
        (norm_nonneg E)
    _ = ‖E‖ * twoSidedTransferSymbolWeight eps n := mul_comm _ _

/-- The exact full two-sign operator-valued composed series is
norm-summable, not merely pointwise convergent on smooth inputs. -/
theorem signedHaarTransferComposed_summable
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) :
    Summable (signedHaarTransferComposed eps E) := by
  apply Summable.of_norm_bounded
    ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left ‖E‖)
  intro n
  exact signedHaarTransferComposed_norm_le eps heps0 heps1 E n

/-- A quantitative nuclear rank-one mass budget for the
COMPOSED transfer factor. In particular, any uniformly bounded
family of geometric right inverses yields O(eps). -/
theorem signedHaarTransferComposed_total_norm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) :
    (∑' n : ℕ, ‖signedHaarTransferComposed eps E n‖) ≤
      ‖E‖ * (4 * eps / (1 - eps) ^ 3) := by
  have hSummable : Summable (fun n : ℕ =>
      ‖signedHaarTransferComposed eps E n‖) :=
    Summable.of_nonneg_of_le
      (fun n => norm_nonneg _)
      (signedHaarTransferComposed_norm_le eps heps0 heps1 E)
      ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left ‖E‖)
  calc
    (∑' n : ℕ, ‖signedHaarTransferComposed eps E n‖) ≤
        ∑' n : ℕ, ‖E‖ * twoSidedTransferSymbolWeight eps n :=
      hSummable.tsum_le_tsum
        (signedHaarTransferComposed_norm_le eps heps0 heps1 E)
        ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left ‖E‖)
    _ = ‖E‖ * (∑' n : ℕ, twoSidedTransferSymbolWeight eps n) := by
      rw [tsum_mul_left]
    _ ≤ ‖E‖ * (4 * eps / (1 - eps) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (twoSidedTransferSymbolWeight_tsum_bound eps heps0 heps1).2
        (norm_nonneg E)

end ArithCoh.Archimedean.WentworthForward
end
