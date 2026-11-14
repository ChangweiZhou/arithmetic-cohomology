module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverHeatDirectSumCore
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTermCore
public import RequestProject.Jorgenson.ForwardHeatTwoTermExpansionRemainderCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Original covering heat estimate and its actual TwoTermExpansion, derived from the accepted full-heat direct sum.
Validation status belongs to a separate source-bound receipt. The defective cover summability and SpectralControl declarations are not imported. -/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual double cover has two times the base theta heat
leading coefficient and zero local heat constant. -/
theorem spinDoubleCoverHeat_twoTerm
    (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : 0 < b) (ht : 0 < t) (ht1 : t ≤ 1) :
    |spinDoubleCoverHeat c a b t -
      (2*(b/(4*Real.pi)))/t| ≤
        (2*originalSpinHeatErrorConstant a b)*t := by
  let L : ℝ := b/(4*Real.pi)
  let K : ℝ := originalSpinHeatErrorConstant a b
  have hS := spinHalfFourierHeat_twoTerm
    a b t hb ht ht1 false false
  have hT := spinHalfFourierHeat_twoTerm
    a b t hb ht ht1 (spinCoverEpsilon c) (spinCoverDelta c)
  have heq : spinDoubleCoverHeat c a b t - (2*L)/t =
      (spinHalfFourierHeat a b false false t - L/t) +
      (spinHalfFourierHeat a b (spinCoverEpsilon c)
        (spinCoverDelta c) t - L/t) := by
    rw [spinDoubleCoverHeat_eq_scalar_add_spin c a b t hb.ne' ht]
    ring
  rw [heq]
  calc
    _ ≤ |spinHalfFourierHeat a b false false t - L/t| +
      |spinHalfFourierHeat a b (spinCoverEpsilon c)
        (spinCoverDelta c) t - L/t| := abs_add_le _ _
    _ ≤ K*t+K*t := by
      have hs : |spinHalfFourierHeat a b false false t - L/t| ≤ K*t := by
        simpa only [sub_zero,div_div,L,K] using hS
      have ht' :
          |spinHalfFourierHeat a b (spinCoverEpsilon c)
            (spinCoverDelta c) t - L/t| ≤ K*t := by
        simpa only [sub_zero,div_div,L,K] using hT
      linarith
    _ = _ := by ring

/-- The double-cover 2-term heat expansion is populated from the
ACTUAL scalar+spin heat identity and the two independently obtained
original heat remainder bounds, not an assumed base-change formula. -/
def spinDoubleCoverTwoTermExpansion
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    TwoTermExpansion (spinDoubleCoverIndexEigenvalue c a b) where
  leading := 2*(b/(4*Real.pi))
  constantTerm := 0
  exponent := 1
  exponent_pos := zero_lt_one
  time := 1
  time_pos := zero_lt_one
  errorConstant := 2*originalSpinHeatErrorConstant a b
  errorConstant_nonneg := by
    exact mul_nonneg (by norm_num)
      (originalSpinHeatErrorConstant_nonneg a b hb)
  remainder := fun t ht ht1 => by
    change |spinDoubleCoverHeat c a b t -
      (2*(b/(4*Real.pi)))/t - 0| ≤
      (2*originalSpinHeatErrorConstant a b)*t^(1 : ℝ)
    simpa only [Real.rpow_one,sub_zero] using
      spinDoubleCoverHeat_twoTerm c a b t hb ht ht1

end ArithCoh.Jorgenson.ForwardFlatTorus
