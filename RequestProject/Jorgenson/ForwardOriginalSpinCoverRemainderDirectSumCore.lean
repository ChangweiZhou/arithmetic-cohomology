module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverZeroModeCore
public import RequestProject.Jorgenson.ForwardOriginalSpinZeroModeCore
public import RequestProject.Jorgenson.ForwardOriginalSpinCoverTwoTermCore
public import RequestProject.Jorgenson.ForwardOriginalSpinTwoTermExpansionCore
public import RequestProject.Jorgenson.ForwardSpinEllipticSpectralControlCore
public import Mathlib.Tactic.Ring

/-! Original actual cutoff-remainder direct sum, retaining cover/scalar/spin zero counts 1/1/0 and Ioc 0 1.
Validation status belongs to a separate source-bound receipt. No cover Mellin convergence, zeta sum, determinant or geometric normalization is supplied. -/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The SAME actual heat-remainder function on the covering torus
is the sum of its base scalar and nontrivial spin remainders for
every POSITIVE time. This uses the true zero-mode multiplicities
and the true covering heat identity; it does not postulate Mellin
linearity or a spectral determinant value. -/
theorem originalCoverHeatRemainder_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) :
    twoTermHeatRemainder
      (spinDoubleCoverIndexEigenvalue c a b)
      (spinDoubleCoverTwoTermExpansion c a b hb) 1 t =
    twoTermHeatRemainder
      (spinHalfIndexEigenvalue a b false false)
      (originalSpinTwoTermExpansion a b hb false false) 1 t +
    twoTermHeatRemainder
      (spinHalfIndexEigenvalue a b (spinCoverEpsilon c)
        (spinCoverDelta c))
      (originalSpinTwoTermExpansion a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)) 1 t := by
  have hc := spinDoubleCoverHeat_eq_scalar_add_spin c a b t hb.ne' ht
  have hzC := spinDoubleCoverZeroIndex_card_one c a b hb.ne'
  have hzS := originalUntwistedZeroIndex_card_one a b hb
  have hzT := originalSpinZeroIndex_card_zero a b hb
    (spinCoverEpsilon c) (spinCoverDelta c)
    (spinCoverCharacter_nontrivial c)
  unfold twoTermHeatRemainder positiveHeatFunction
  rw [hzC,hzS,hzT]
  simp only [spinDoubleCoverTwoTermExpansion, originalSpinTwoTermExpansion,
    Nat.cast_one, Nat.cast_zero, add_zero, sub_zero]
  change
    ((((spinDoubleCoverHeat c a b t - 1 : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((2*(b/(4*Real.pi)))/u-1 : ℝ) : ℂ)) t)) =
    (((spinHalfFourierHeat a b false false t-1 : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((b/(4*Real.pi))/u-1 : ℝ) : ℂ)) t) +
    (((spinHalfFourierHeat a b (spinCoverEpsilon c)
      (spinCoverDelta c) t : ℝ) : ℂ) -
      (Ioc (0 : ℝ) 1).indicator
        (fun u : ℝ => (((b/(4*Real.pi))/u : ℝ) : ℂ)) t)
  by_cases hcut : t ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hcut]
    rw [hc]
    push_cast
    ring
  · simp only [indicator_of_notMem hcut]
    rw [hc]
    push_cast
    ring

end ArithCoh.Jorgenson.ForwardFlatTorus
