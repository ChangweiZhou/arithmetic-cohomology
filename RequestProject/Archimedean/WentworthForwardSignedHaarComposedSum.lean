module

public import RequestProject.Archimedean.WentworthForwardSignedHaarComposedNuclear
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# An ACTUAL bounded operator from the full composed two-sign Haar series

The previous producer bounded the sum of norms of the two-sign
rank-two transfer blocks AFTER composition with an arbitrary
bounded complex-linear right factor. Here we construct the literal
norm-convergent operator-valued tsum, and transfer the numerical
ℓ¹ estimate to its actual operator norm.

This is necessary for Wentworth 3.5 but not sufficient for
Corollary 3.6: a norm-small bounded operator is not automatically
a trace-class perturbation with a zeta/Fredholm determinant.
Identification of the right factor as geometric E_R^{-1} and of
this operator as the ACTUAL jump remainder is still missing.

Source-only producer: no Lean compilation or CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthForward

open ArithCoh.Archimedean.WentworthCircle
open ArithCoh.Archimedean.WentworthFourier

/-- Literal infinite series on the genuine signed Haar Hilbert
space. Its summability for 0 ≤ eps < 1 is proved upstream. -/
noncomputable def signedHaarComposedTransferTotal
    (eps : ℝ) (E : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑' n : ℕ, signedHaarTransferComposed eps E n

/-- Summability of the operator norms, after an arbitrary bounded
right factor; this is stronger than pointwise vector convergence. -/
theorem signedHaarComposedTransferTotal_norm_summable
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) :
    Summable (fun n : ℕ => ‖signedHaarTransferComposed eps E n‖) := by
  exact Summable.of_nonneg_of_le
    (fun n => norm_nonneg _)
    (signedHaarTransferComposed_norm_le eps heps0 heps1 E)
    ((twoSidedTransferSymbolWeight_summable eps heps0 heps1).mul_left ‖E‖)

/-- The ACTUAL infinite composed operator is bounded in operator norm
by its rank-one nuclear mass. Its two signs and zero-mode omission
were fixed at the rank-one producer, not redefined here. -/
theorem signedHaarComposedTransferTotal_opNorm_le
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (E : H →L[ℂ] H) :
    ‖signedHaarComposedTransferTotal eps E‖ ≤
      ‖E‖ * (4 * eps / (1 - eps) ^ 3) := by
  change ‖∑' n : ℕ, signedHaarTransferComposed eps E n‖ ≤ _
  calc
    ‖∑' n : ℕ, signedHaarTransferComposed eps E n‖ ≤
        ∑' n : ℕ, ‖signedHaarTransferComposed eps E n‖ :=
      norm_tsum_le_tsum_norm
        (signedHaarComposedTransferTotal_norm_summable
          eps heps0 heps1 E)
    _ ≤ ‖E‖ * (4 * eps / (1 - eps) ^ 3) :=
      signedHaarTransferComposed_total_norm_le eps heps0 heps1 E

/-- Explicit O(eps) estimate on the half-radius regime for the
ENTIRE operator-valued sum, not just each mode or the sum of symbols.
The only external datum is the specified right-factor norm bound.
For the geometric jump application it must be the actual E_R^{-1}. -/
theorem signedHaarComposedTransferTotal_opNorm_linear
    (eps : ℝ) (heps0 : 0 ≤ eps) (hepsHalf : eps ≤ 1 / 2)
    (E : H →L[ℂ] H) (K : ℝ)
    (hK : 0 ≤ K) (hE : ‖E‖ ≤ K) :
    ‖signedHaarComposedTransferTotal eps E‖ ≤ 32 * K * eps := by
  have heps1 : eps < 1 := by linarith
  calc
    ‖signedHaarComposedTransferTotal eps E‖ ≤
        ∑' n : ℕ, ‖signedHaarTransferComposed eps E n‖ :=
      norm_tsum_le_tsum_norm
        (signedHaarComposedTransferTotal_norm_summable
          eps heps0 heps1 E)
    _ ≤ 32 * K * eps :=
      signedHaarTransferComposed_linear_small_eps
        eps heps0 hepsHalf E K hK hE

end ArithCoh.Archimedean.WentworthForward
end
