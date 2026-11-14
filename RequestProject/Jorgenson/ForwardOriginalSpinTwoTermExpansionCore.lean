module

public import RequestProject.Jorgenson.ForwardHeatTwoTermExpansionRemainderCore
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTermCore

/-! Exact existing actual originalSpinTwoTermExpansion wrapper.
All fields and the original remainder proof are unchanged; accepted original
heat estimates supply the wrapper without a caller-supplied expansion.
 -/

@[expose] public noncomputable section

open Complex Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Export the actual twisted two-term expansion as a fully
CONSTRUCTED spectral interface. Its fields are all supplied
by the original half-spin Fourier + two-Poisson proof chain,
not by a caller's assumed heat remainder or constant. -/
def originalSpinTwoTermExpansion (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) :
    TwoTermExpansion (spinHalfIndexEigenvalue a b ε δ) where
  leading := b/(4*Real.pi)
  constantTerm := 0
  exponent := 1
  exponent_pos := zero_lt_one
  time := 1
  time_pos := zero_lt_one
  errorConstant := originalSpinHeatErrorConstant a b
  errorConstant_nonneg := originalSpinHeatErrorConstant_nonneg a b hb
  remainder := fun t ht ht1 => by
    change |spinHalfFourierHeat a b ε δ t -
      (b/(4*Real.pi))/t - 0| ≤
        originalSpinHeatErrorConstant a b * t ^ (1 : ℝ)
    simpa only [Real.rpow_one] using
      spinHalfFourierHeat_twoTerm a b t hb ht ht1 ε δ

end ArithCoh.Jorgenson.ForwardFlatTorus
end
