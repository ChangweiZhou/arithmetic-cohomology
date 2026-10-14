module

public import RequestProject.Jorgenson.ForwardHeatSpectralControlCore
public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTermCore
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Exact actual raw-spin spectral-control constructor and scalar zero-card.
Every original constructor field is discharged from the accepted literal
raw eigenvalues, summability and b/(4*pi*t)+O(t) heat bound. The scalar
zero-card theorem removes exactly one harmonic frequency. No decay,
Mellin value, near-zero scaling or determinant is assumed. UNCOMPILED. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def originalSpinSpectralControl (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) :
    SpectralControl (spinHalfIndexEigenvalue a b ε δ) where
  eigenvalue_nonneg := fun k => by
    unfold spinHalfIndexEigenvalue spinHalfEigenvalue
    exact flatTorusEigenvalue_nonneg a b
      (spinHalfFrequencyX ε (k 0))
      (spinHalfFrequencyY δ (k 1))
  heat_summable := fun t ht =>
    spinHalfFourierHeat_summable a b t hb.ne' ht ε δ
  time := 1
  time_pos := zero_lt_one
  growth := b/(4*Real.pi)+originalSpinHeatErrorConstant a b
  growth_nonneg := add_nonneg (by positivity)
    (originalSpinHeatErrorConstant_nonneg a b hb)
  trace_le := fun t ht ht1 => by
    let K : ℝ := originalSpinHeatErrorConstant a b
    have hK : 0 ≤ K := originalSpinHeatErrorConstant_nonneg a b hb
    have herror := spinHalfFourierHeat_twoTerm a b t hb ht ht1 ε δ
    have hUpper : spinHalfFourierHeat a b ε δ t ≤
        (b/(4*Real.pi))/t + K*t := by
      have hh := (abs_le.mp herror).2
      dsimp [K] at *
      nlinarith
    have htSq : t^2 ≤ 1 := by nlinarith
    have htK : K*t ≤ K/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left htSq hK]
    change spinHalfFourierHeat a b ε δ t ≤
      (b/(4*Real.pi)+K)/t
    calc
      _ ≤ (b/(4*Real.pi))/t+K*t := hUpper
      _ ≤ (b/(4*Real.pi))/t+K/t := by linarith
      _ = _ := by ring

theorem originalUntwistedZeroIndex_card_one
    (a b : ℝ) (hb : 0 < b) :
    Nat.card (ZeroIndex (spinHalfIndexEigenvalue a b false false)) = 1 := by
  have hz := flatTorusFrequency_zero_card a b hb.ne'
  simpa only [ZeroIndex, spinHalfIndexEigenvalue, spinHalfEigenvalue,
    spinHalfFrequencyX, spinHalfFrequencyY, halfTwist,
    Bool.false_eq_true, ↓reduceIte, add_zero] using hz

end ArithCoh.Jorgenson.ForwardFlatTorus
