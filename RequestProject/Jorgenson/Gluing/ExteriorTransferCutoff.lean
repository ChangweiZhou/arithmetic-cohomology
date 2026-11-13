module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferLinear

/-!
# The exterior transfer, part 5: the concrete cutoffs (T5/T6)

`radialCut a b u = smoothTransition ((|u|² − a²)/(b² − a²))`: smooth, `0` on `|u| ≤ a`, `1` on
`|u| ≥ b`. For the two-circle cut `4|τ| < ρ₁ < ρ₂ < ¼` with midpoint `m = (ρ₁ + ρ₂)/2`:

* `firstCut`: `κ₁ = 0` on `|u| ≤ ρ₁`, `κ₁ = 1` on `|u| ≥ m` (so `= 1` near the cap circle
  `|u| = ρ₂`);
* `secondCut`: `κ₂ = 0` on `|w| ≤ |τ|/ρ₂`, `κ₂ = 1` on `|w| ≥ |τ|/m` (so `= 1` near the cap
  circle `|w| = |τ|/ρ₁`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter
open ArithCoh.Jorgenson.Degeneration.Plumbing

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-- The smooth radial cutoff, `0` on `|u| ≤ a` and `1` on `|u| ≥ b`. -/
def radialCut (a b : ℝ) (u : ℂ) : ℝ :=
  Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem radialCut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (radialCut a b) := by
  have h1 : ContDiff ℝ ∞ (fun u : ℂ => (‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp h1

theorem radialCut_zero {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) {u : ℂ} (hu : ‖u‖ ≤ a) :
    radialCut a b u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg u]
  · nlinarith

theorem radialCut_one {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) {u : ℂ} (hu : b ≤ ‖u‖) :
    radialCut a b u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  rw [le_div_iff₀ hd]
  nlinarith

section Concrete

variable (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

include h₁ in
theorem tau_lt_rho₁ : ‖τ.value‖ < ρ₁ := by
  have := norm_pos_iff.mpr τ.nonzero; linarith

include h₁ h₁₂ h₂ in
theorem mid_props : ρ₁ < (ρ₁ + ρ₂) / 2 ∧ (ρ₁ + ρ₂) / 2 < ρ₂ ∧ (ρ₁ + ρ₂) / 2 < 1 / 4 ∧
    0 < ρ₁ := by
  have := norm_pos_iff.mpr τ.nonzero
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The first-disk cutoff**: `0` on `|u| ≤ ρ₁`, `1` on `|u| ≥ (ρ₁ + ρ₂)/2`. -/
def firstCut : TransferCutoff τ where
  κ := radialCut ρ₁ ((ρ₁ + ρ₂) / 2)
  smooth := radialCut_contDiff _ _
  a := ρ₁
  ha := tau_lt_rho₁ τ h₁
  zero _ hu := radialCut_zero (mid_props τ h₁ h₁₂ h₂).1 (mid_props τ h₁ h₁₂ h₂).2.2.2.le hu
  one _ hu := radialCut_one (mid_props τ h₁ h₁₂ h₂).1 (mid_props τ h₁ h₁₂ h₂).2.2.2.le
    (by linarith [(mid_props τ h₁ h₁₂ h₂).2.2.1])

theorem firstCut_one {u : ℂ} (hu : (ρ₁ + ρ₂) / 2 ≤ ‖u‖) : (firstCut τ h₁ h₁₂ h₂).κ u = 1 :=
  radialCut_one (mid_props τ h₁ h₁₂ h₂).1 (mid_props τ h₁ h₁₂ h₂).2.2.2.le hu

include h₁ h₁₂ h₂ in
theorem second_radii : ‖τ.value‖ < ‖τ.value‖ / ρ₂ ∧ ‖τ.value‖ / ρ₂ < ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) ∧
    ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) < ‖τ.value‖ / ρ₁ ∧ ‖τ.value‖ / ρ₁ < 1 / 4 := by
  have ht := norm_pos_iff.mpr τ.nonzero
  obtain ⟨m1, m2, m3, m4⟩ := mid_props τ h₁ h₁₂ h₂
  have hm : 0 < (ρ₁ + ρ₂) / 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · exact div_lt_div_of_pos_left ht hm m2
  · exact div_lt_div_of_pos_left ht m4 m1
  · rw [div_lt_iff₀ m4]; linarith

/-- **The second-disk cutoff**: `0` on `|w| ≤ |τ|/ρ₂`, `1` on `|w| ≥ |τ|/((ρ₁ + ρ₂)/2)`. -/
def secondCut : TransferCutoff τ where
  κ := radialCut (‖τ.value‖ / ρ₂) (‖τ.value‖ / ((ρ₁ + ρ₂) / 2))
  smooth := radialCut_contDiff _ _
  a := ‖τ.value‖ / ρ₂
  ha := (second_radii τ h₁ h₁₂ h₂).1
  zero _ hu := radialCut_zero (second_radii τ h₁ h₁₂ h₂).2.1
    ((norm_nonneg _).trans (second_radii τ h₁ h₁₂ h₂).1.le) hu
  one _ hu := radialCut_one (second_radii τ h₁ h₁₂ h₂).2.1
    ((norm_nonneg _).trans (second_radii τ h₁ h₁₂ h₂).1.le)
    (by linarith [(second_radii τ h₁ h₁₂ h₂).2.2.1, (second_radii τ h₁ h₁₂ h₂).2.2.2])

theorem secondCut_one {w : ℂ} (hw : ‖τ.value‖ / ((ρ₁ + ρ₂) / 2) ≤ ‖w‖) :
    (secondCut τ h₁ h₁₂ h₂).κ w = 1 :=
  radialCut_one (second_radii τ h₁ h₁₂ h₂).2.1
    ((norm_nonneg _).trans (second_radii τ h₁ h₁₂ h₂).1.le) hw

end Concrete

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
