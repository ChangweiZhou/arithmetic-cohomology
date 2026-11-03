import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact real endpoint scaling for the rational Gamma certificate. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOne

/-- The cutoff 32 makes every fifth-root endpoint an integer power of two. -/
theorem cutoff_rpow (a : ℕ) : (32 : ℝ) ^ ((a : ℝ) / 5) = 2 ^ a := by
  calc
    (32 : ℝ) ^ ((a : ℝ) / 5) = ((2 : ℝ) ^ (5 : ℝ)) ^ ((a : ℝ) / 5) := by
      norm_num [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((5 : ℝ) * ((a : ℝ) / 5)) :=
      (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (a : ℝ) := by congr 1; ring
    _ = (2 : ℝ) ^ a := Real.rpow_natCast _ _

theorem cutoff_rpow_shift (a n : ℕ) :
    (32 : ℝ) ^ ((n : ℝ) + (a : ℝ) / 5) = 32 ^ n * 2 ^ a := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, cutoff_rpow]

/-- The actual monomial integral, with its integrability at zero justified by
positive exponent parameter. -/
theorem cutoff_monomial_integral (a n : ℕ) (ha : 0 < a) :
    (∫ t : ℝ in 0..32, t ^ ((n : ℝ) + (a : ℝ) / 5 - 1)) =
      (32 : ℝ) ^ n * 2 ^ a / ((n : ℝ) + (a : ℝ) / 5) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hapos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hs : 0 < (n : ℝ) + (a : ℝ) / 5 := by positivity
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) <
    (n : ℝ) + (a : ℝ) / 5 - 1))]
  have he : (n : ℝ) + (a : ℝ) / 5 - 1 + 1 = (n : ℝ) + (a : ℝ) / 5 := by ring
  rw [he, Real.zero_rpow hs.ne', sub_zero, cutoff_rpow_shift]

end ArithCoh.Parshin.IterationFortyOne
