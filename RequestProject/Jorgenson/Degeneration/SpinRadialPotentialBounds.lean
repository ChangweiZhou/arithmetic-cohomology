module
public import RequestProject.Jorgenson.Degeneration.SpinRadialBarrier

/-! # Bounds on the actual separated spin potential

The lower bound -1/2 is independent of the mode and cylinder length. The absolute
bound is for fixed length/mode, and is not a uniform degeneration estimate.
-/
@[expose] public noncomputable section
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialPotential_uniform_lower {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    -(1 / 2 : ℝ) ≤ radialPotential ℓ k r := by
  have hh := radialPotential_lower hℓ k r
  have hn : 0 ≤ k ^ 2 / (2 * warp ℓ r ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem radialPotential_ratio_formula {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    radialPotential ℓ k r = (k / ℓ) ^ 2 / Real.cosh r ^ 2 -
      (k / ℓ) * Real.sinh r / Real.cosh r ^ 2 := by
  unfold radialPotential warp
  field_simp

theorem radialPotential_abs_bound {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k r : ℝ) :
    |radialPotential ℓ k r| ≤ (k / ℓ) ^ 2 + |k / ℓ| := by
  have hc := Real.one_le_cosh r
  have hp := Real.cosh_pos r
  have hs : |Real.sinh r| ≤ Real.cosh r := by
    rw [Real.abs_sinh, ← Real.cosh_abs r]
    exact (Real.sinh_lt_cosh _).le
  have hc2 : 1 ≤ Real.cosh r ^ 2 := by nlinarith
  have hs2 : |Real.sinh r| ≤ Real.cosh r ^ 2 := by nlinarith
  have hfirst : |(k / ℓ) ^ 2 / Real.cosh r ^ 2| ≤ (k / ℓ) ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc2 (sq_nonneg (k / ℓ))]
  have hsecond : |(k / ℓ) * Real.sinh r / Real.cosh r ^ 2| ≤ |k / ℓ| := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.cosh r))]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr
      (mul_le_mul_of_nonneg_left hs2 (abs_nonneg (k / ℓ)))
  rw [radialPotential_ratio_formula hℓ]
  exact (abs_sub _ _).trans (add_le_add hfirst hsecond)

theorem radialPotential_contDiff {ℓ : ℝ} (hℓ : ℓ ≠ 0) (k : ℝ) :
    ContDiff ℝ ∞ (radialPotential ℓ k) := by
  have he : radialPotential ℓ k = fun r => (k / ℓ) ^ 2 / Real.cosh r ^ 2 -
      (k / ℓ) * Real.sinh r / Real.cosh r ^ 2 := funext (radialPotential_ratio_formula hℓ k)
  rw [he]
  exact (contDiff_const.div (Real.contDiff_cosh.pow 2)
    (fun r => pow_ne_zero 2 (Real.cosh_pos r).ne')).sub
      ((contDiff_const.mul Real.contDiff_sinh).div (Real.contDiff_cosh.pow 2)
        (fun r => pow_ne_zero 2 (Real.cosh_pos r).ne'))

end ArithCoh.Jorgenson.Degeneration.Spin
