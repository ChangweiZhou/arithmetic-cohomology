module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderDeckGrowth
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Convergence of genuine hyperbolic Gaussian orbital sums

These estimates are for a fixed nonzero cylinder length. Their constants depend on
that length. Uniform degeneration bounds and the actual heat-kernel identification
are separate obligations; no heat kernel is supplied by this summability result.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

theorem summable_integer_gaussian {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
    intro n
    have hh : n ≤ n ^ 2 := by nlinarith
    exact_mod_cast hh
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [Int.cast_natCast] using hn
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hn

theorem hyperbolic_deck_gaussian_bound (ℓ r θ s φ : ℝ) {a : ℝ} (ha : 0 < a) (n : ℤ) :
    Real.exp (-a * dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) ^ 2) ≤
      Real.exp (a * deckHeightOffset ℓ r θ s φ ^ 2) *
        Real.exp (-(a * ℓ ^ 2 / 2) * (n : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := deck_distance_sq_lower ℓ r θ s φ n
  nlinarith

/-- Absolute convergence of the genuine-distance orbital Gaussian for each nonzero length. -/
theorem hyperbolic_deck_gaussian_summable {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (r θ s φ : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp
      (-a * dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) ^ 2)) := by
  have hp : 0 < a * ℓ ^ 2 / 2 := div_pos (mul_pos ha (sq_pos_of_ne_zero hℓ)) (by norm_num)
  have hs := (summable_integer_gaussian hp).mul_left
    (Real.exp (a * deckHeightOffset ℓ r θ s φ ^ 2))
  exact hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le)
    (hyperbolic_deck_gaussian_bound ℓ r θ s φ ha)

end ArithCoh.Jorgenson.Degeneration.Cylinder
