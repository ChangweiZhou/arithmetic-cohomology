module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspLimit

/-! # The actual grafted metric has a fixed punctured-disk cusp limit

The reflected endpoint cutoff is eventually absent on each fixed punctured
coordinate point. This is the geometric density limit, not an assumed limit.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def graftedCuspDensity (A : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - endCutoff (Real.log ‖z‖)) * cuspDensity z + endCutoff (Real.log ‖z‖) * A z

theorem reflected_cutoff_eventually_zero {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    {z : ℂ} (hz : z ≠ 0) :
    ∀ᶠ t in F, endCutoff (Real.log ‖neckSwap (τ t) z‖) = 0 := by
  have he := (parameterLogLength_tendsto τ hτ).eventually
    (eventually_ge_atTop (-Real.log ‖z‖ + 2 * Real.log 2))
  filter_upwards [he] with t ht
  rw [neckSwap_log (τ t) hz]
  apply endCutoff_zero
  linarith

/-- The opposite end really disappears, and the remaining model converges to the cusp. -/
theorem neckDensity_tendsto_graftedCusp {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    (A₁ A₂ : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Tendsto (fun t => neckDensity (τ t) A₁ A₂ z) F (𝓝 (graftedCuspDensity A₁ z)) := by
  have h := ((neckModelDensity_tendsto_cusp τ hτ hz hz1).const_mul
    (1 - endCutoff (Real.log ‖z‖))).add_const (endCutoff (Real.log ‖z‖) * A₁ z)
  apply h.congr'
  filter_upwards [reflected_cutoff_eventually_zero τ hτ hz] with t ht
  simp only [neckDensity, ht, sub_zero, zero_mul, add_zero]

theorem cuspDensity_pos {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) : 0 < cuspDensity z :=
  one_div_pos.mpr (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (sq_pos_of_ne_zero (Real.log_neg (norm_pos_iff.mpr hz) hz1).ne))

theorem graftedCuspDensity_pos (A : ℂ → ℝ) {z : ℂ}
    (hz : z ≠ 0) (hz1 : ‖z‖ < 1) (hA : 0 < A z) : 0 < graftedCuspDensity A z :=
  convex_pair_pos (endCutoff_nonneg _) (endCutoff_le_one _) (cuspDensity_pos hz hz1) hA

/-- A genuine background-metric bound suffices for the limiting cusp-area domination. -/
theorem graftedCuspDensity_le_cusp (A : ℂ → ℝ) {z : ℂ} (hA : A z ≤ cuspDensity z) :
    graftedCuspDensity A z ≤ cuspDensity z := by
  have he := mul_le_mul_of_nonneg_left hA (endCutoff_nonneg (Real.log ‖z‖))
  unfold graftedCuspDensity
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Plumbing
