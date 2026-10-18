module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# GENUINE half-characteristic Fourier spectrum on the complex elliptic torus

Jorgenson's elliptic anchor must treat spin/character-twisted spectral
operators, not just the untwisted square scalar determinant.

For a flat line character with holonomies (-1)^epsilon, (-1)^delta
around the two primitive cycles, the genuine Fourier plane wave has
frequencies m+epsilon/2 and n+delta/2. The original differentiated
flat-torus differential expression therefore has eigenvalue

  λ_(m,n;eps,del) = 4*pi²/b² *
    ((n+del/2-a*(m+eps/2))² + b²*(m+eps/2)²).

We specialize to the ACTUAL half-characteristics epsilon,delta∈{0,1}
and prove the nontrivial ones have a UNIFORM SPECTRAL GAP:

  λ_(m,n) >= flatTorusCoercivity(a,b)/4 > 0.

This is an original spectral producer needed for twisted determinant
and the absence of a zero mode in nontrivial spin sectors. It does
NOT yet construct the global spin bundle on a plumbed compact
genus-two surface, nor give the spectral determinant or Quillen
constant of the elliptic flat line.

This module supplies the differentiated half-spin modes and their spectral gap.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- A literal half-integral Floquet character shift. -/
def halfTwist (ε : Bool) : ℝ := if ε then 1 / 2 else 0

def spinHalfFrequencyX (ε : Bool) (m : ℤ) : ℝ :=
  (m : ℝ) + halfTwist ε

def spinHalfFrequencyY (δ : Bool) (n : ℤ) : ℝ :=
  (n : ℝ) + halfTwist δ

/-- Genuine original differentiated operator's Fourier eigenvalue,
not a newly postulated spectral number. -/
def spinHalfEigenvalue (a b : ℝ) (ε δ : Bool) (m n : ℤ) : ℝ :=
  flatTorusEigenvalue a b
    (spinHalfFrequencyX ε m) (spinHalfFrequencyY δ n)

def spinHalfPlaneWave (ε δ : Bool) (m n : ℤ) (x y : ℝ) : ℂ :=
  flatPlaneWave (spinHalfFrequencyX ε m)
    (spinHalfFrequencyY δ n) x y

theorem spinHalfPlaneWave_eigenfunction (a b : ℝ)
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    flatTorusLaplacian a b (spinHalfPlaneWave ε δ m n) x y =
      (spinHalfEigenvalue a b ε δ m n : ℂ) *
        spinHalfPlaneWave ε δ m n x y := by
  exact flatTorusLaplacian_planeWave a b
    (spinHalfFrequencyX ε m) (spinHalfFrequencyY δ n) x y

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

end ArithCoh.Jorgenson.ForwardFlatTorus
