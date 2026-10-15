module

public import RequestProject.Jorgenson.ForwardFlatTorusHalfFrequencyCore
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummabilityCore
public import RequestProject.Jorgenson.ForwardFlatTorusSpinHeatSummabilityCore
public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Original nontrivial half-spin numerical gap, zero-index emptiness and cardinality zero.
Validation status belongs to a separate source-bound receipt. No holomorphic line, frame or zero-mode norm is supplied. -/

@[expose] public noncomputable section

open Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- An integer plus one half is at least one-half away from
zero. This is the arithmetic root of the spin spectral gap. -/
theorem integerPlusHalf_sq_ge_quarter (m : ℤ) :
    (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
  by_cases hm : 0 ≤ m
  · have hmr : 0 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hm1 : m ≤ -1 := by omega
    have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    nlinarith

theorem spinHalfEigenvalue_gap_of_xTwist
    (a b : ℝ) (hb : b ≠ 0) (δ : Bool) (m n : ℤ) :
    flatTorusCoercivity a b / 4 ≤
      spinHalfEigenvalue a b true δ m n := by
  have hc := flatTorusCoercivity_pos a b
  have hspec := flatTorusEigenvalue_coercive a b
    (spinHalfFrequencyX true m) (spinHalfFrequencyY δ n) hb
  have hfreq :
      (1 / 4 : ℝ) ≤
        (spinHalfFrequencyX true m) ^ 2 +
          (spinHalfFrequencyY δ n) ^ 2 := by
    have h := integerPlusHalf_sq_ge_quarter m
    dsimp [spinHalfFrequencyX,halfTwist]
    nlinarith [sq_nonneg (spinHalfFrequencyY δ n)]
  unfold spinHalfEigenvalue
  calc
    flatTorusCoercivity a b / 4 ≤
        flatTorusCoercivity a b *
          ((spinHalfFrequencyX true m) ^ 2 +
            (spinHalfFrequencyY δ n) ^ 2) := by nlinarith
    _ ≤ _ := hspec

theorem spinHalfEigenvalue_gap_of_yTwist
    (a b : ℝ) (hb : b ≠ 0) (ε : Bool) (m n : ℤ) :
    flatTorusCoercivity a b / 4 ≤
      spinHalfEigenvalue a b ε true m n := by
  have hc := flatTorusCoercivity_pos a b
  have hspec := flatTorusEigenvalue_coercive a b
    (spinHalfFrequencyX ε m) (spinHalfFrequencyY true n) hb
  have hfreq :
      (1 / 4 : ℝ) ≤
        (spinHalfFrequencyX ε m) ^ 2 +
          (spinHalfFrequencyY true n) ^ 2 := by
    have h := integerPlusHalf_sq_ge_quarter n
    dsimp [spinHalfFrequencyY,halfTwist]
    nlinarith [sq_nonneg (spinHalfFrequencyX ε m)]
  unfold spinHalfEigenvalue
  calc
    flatTorusCoercivity a b / 4 ≤
        flatTorusCoercivity a b *
          ((spinHalfFrequencyX ε m) ^ 2 +
            (spinHalfFrequencyY true n) ^ 2) := by nlinarith
    _ ≤ _ := hspec

/-- Every NONTRIVIAL half-characteristic is uniformly separated
from the zero mode of the untwisted scalar Laplacian. -/
theorem spinHalfEigenvalue_nontrivial_gap
    (a b : ℝ) (hb : b ≠ 0) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) (m n : ℤ) :
    0 < flatTorusCoercivity a b / 4 ∧
      flatTorusCoercivity a b / 4 ≤
        spinHalfEigenvalue a b ε δ m n := by
  constructor
  · exact div_pos (flatTorusCoercivity_pos a b) (by norm_num)
  · rcases htwist with hε | hδ
    · subst ε
      exact spinHalfEigenvalue_gap_of_xTwist a b hb δ m n
    · subst δ
      exact spinHalfEigenvalue_gap_of_yTwist a b hb ε m n

/-- The twisted operator has NO harmonic zero mode for any of the
three nontrivial elliptic half-spin structures. -/
theorem spinHalfEigenvalue_nontrivial_ne_zero
    (a b : ℝ) (hb : b ≠ 0) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) (m n : ℤ) :
    spinHalfEigenvalue a b ε δ m n ≠ 0 := by
  have hg := spinHalfEigenvalue_nontrivial_gap a b hb ε δ htwist m n
  exact (lt_of_lt_of_le hg.1 hg.2).ne'

/-- Original nontrivial elliptic spin sectors have EMPTY zero
eigenspaces; the only odd-character zero mode is the untwisted
sector, treated separately in the scalar series. -/
theorem originalSpinZeroIndex_empty
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    IsEmpty (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) := by
  refine ⟨fun k => ?_⟩
  have h := spinHalfEigenvalue_nontrivial_ne_zero
    a b hb.ne' ε δ htwist (k.val 0) (k.val 1)
  exact h k.property

theorem originalSpinZeroIndex_card_zero
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    Nat.card (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) = 0 := by
  letI : IsEmpty (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) :=
    originalSpinZeroIndex_empty a b hb ε δ htwist
  letI : Fintype (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) :=
    Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card]

end ArithCoh.Jorgenson.ForwardFlatTorus
