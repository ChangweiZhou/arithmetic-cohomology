module

public import RequestProject.Archimedean.WentworthFourierTransferTraceBound

set_option autoImplicit false

/-! Exact scalar-weight declarations extracted without changing names or bodies. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierTransferOperator

open ArithCoh.Archimedean.WentworthFourier

/-- Positive singular-value multiplier of one Fourier orientation on
scalar summation indices: index n represents physical frequency n+1.
The already checked `twoSidedTransferSymbolWeight` counts both ±n. -/
def transferAbsWeight (eps : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * twoSidedTransferSymbolWeight eps n

theorem transferAbsWeight_nonneg (eps : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (n : ℕ) :
    0 ≤ transferAbsWeight eps n :=
  mul_nonneg (by norm_num) (twoSidedTransferSymbolWeight_nonneg eps heps0 heps1 n)

end ArithCoh.Archimedean.WentworthFourierTransferOperator

end
