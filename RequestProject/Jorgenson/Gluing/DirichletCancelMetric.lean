module

public import RequestProject.Jorgenson.Gluing.GateCleanupCapProfile

/-!
# Dirichlet cancellation, part 3: does the metric on `X°` agree on fibre and capped base?

The transport step of `hδ` (`DirichletCancelForm.hδ_of_dirichletSplit`, the isometries
`X°ᵢ ⊂ fibᵢ ≅ X°ᵢ ⊂ capᵢ`; risk R2) needs the two metrics to agree on the exterior region `X°`.
On a marked/neck chart `z`, with the cut circle at `|z| = r₀`, `X°` contains the annulus
`r₀ ≤ |z| < 1` of the chart. There:

* the **fibre** (`flatNeckDensity τ A₁ A₂`) is `(1 - c(z))|z|⁻² + c(z) A₁(z)` once
  `|τ/z| ≤ ¼`, with `c(z) = endCutoff (log |z|)` (`flatNeckDensity_eq_of_swap_small`);
* the **convex-capped base** (`cappedDensity' a δ`, `GateCleanupCapProfile`) is
  `(1 - c'(z)) capProfile' δ z + c'(z) a(z)` with `c'(z) = outerCut z
  = smoothTransition ((|z|² - 1/16)/(3/16))`.

Both cutoffs are `0` on `|z| ≤ ¼` and `1` on `|z| ≥ ½`, but they are **different functions** on
the band `¼ < |z| < ½` (`endCutoff` is a transition in `log |z|`, `outerCut` in `|z|²`). So:

* `flatNeckDensity_eq_cappedDensity'_of_outer`, `…_of_inner`: with matched background
  (`A₁ = a` on the unit disk) the two densities agree on `|z| ≥ ½` and on
  `max(4|τ|, √2 δ) ≤ |z| ≤ ¼`;
* on the band `¼ < |z| < ½`, `flatNeckDensity - cappedDensity' = (endCutoff (log|z|) - outerCut z)
  (A₁ z - |z|⁻²)` (`flatNeckDensity_sub_cappedDensity'`): they agree only where `A₁ = |z|⁻²` or
  the two cutoffs coincide.
  Since `X°` must contain this band (the cut sits in the flat cylinder `|z| ≤ ¼`), the
  **existing** `cappedBaseWeight'` does **not** make `X° ⊂ capᵢ` isometric to `X° ⊂ fibᵢ`.

**Repair** (`matchedCappedDensity`): cap with the fibre's own cutoff,
`matchedCappedDensity a δ z = c(z) a(z) + (1 - c(z)) capProfile' δ z`, `c = logCut`
(`= endCutoff (log |z|)` for `z ≠ 0`, `0` on `|z| ≤ ¼`, smooth: `logCut_contDiff`).
Then (`flatNeckDensity_eq_matchedCappedDensity`) the fibre and capped densities are **equal** on
the whole exterior collar `max(4|τ|, √2 δ) ≤ |z| < 1` of the chart; it is still exactly the
convex cap on `|z| ≤ ¼` (`matchedCappedDensity_inner`, so the curvature and the cap Robin analysis
of `CapLichnerowicz*` apply unchanged), equals the background on `|z| ≥ ½`
(`matchedCappedDensity_outer`), is positive, and smooth wherever the background is. Replacing
`cappedDensity'` by it in the base weight is a matched-pair weight like the old one (the
pair-Polyakov gates go through verbatim), which is left to the gate files.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

open ArithCoh.Jorgenson.Gluing
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing

/-- `|τ/z| ≤ ¼` when `4|τ| ≤ |z|`. -/
theorem norm_neckSwap_le {τ : Parameter} {z : ℂ} (hz : 4 * ‖τ.value‖ ≤ ‖z‖) :
    ‖neckSwap τ z‖ ≤ 1 / 4 := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  have hz0 : 0 < ‖z‖ := by linarith
  rw [neckSwap, norm_div, div_le_iff₀ hz0]
  linarith

/-- The second end cutoff vanishes on `|z| ≥ 4|τ|`. -/
theorem endCutoff_swap_eq_zero {τ : Parameter} {z : ℂ} (hz : 4 * ‖τ.value‖ ≤ ‖z‖) :
    endCutoff (Real.log ‖neckSwap τ z‖) = 0 := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.2 τ.nonzero
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hpos : 0 < ‖neckSwap τ z‖ := by
    rw [neckSwap, norm_div]; exact div_pos hτ (norm_pos_iff.2 hz0)
  exact endCutoff_log_zero hpos (norm_neckSwap_le hz)

/-- **The fibre density away from the second end**: on `|z| ≥ 4|τ|`,
`flatNeckDensity = (1 - c)|z|⁻² + c A₁`, `c = endCutoff (log |z|)`. -/
theorem flatNeckDensity_eq_of_swap_small (τ : Parameter) (A₁ A₂ : ℂ → ℝ) {z : ℂ}
    (hz : 4 * ‖τ.value‖ ≤ ‖z‖) :
    flatNeckDensity τ A₁ A₂ z =
      (1 - endCutoff (Real.log ‖z‖)) * (‖z‖ ^ 2)⁻¹ + endCutoff (Real.log ‖z‖) * A₁ z := by
  simp [flatNeckDensity, endCutoff_swap_eq_zero hz]

/-- Fibre = convex-capped base on the outer part `|z| ≥ ½` (matched background). -/
theorem flatNeckDensity_eq_cappedDensity'_of_outer (τ : Parameter) {A₁ A₂ a : ℂ → ℝ} (δ : ℝ)
    {z : ℂ} (hA : A₁ z = a z) (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    flatNeckDensity τ A₁ A₂ z = cappedDensity' a δ z := by
  have h4 : 4 * ‖τ.value‖ ≤ ‖z‖ := by linarith [τ.small]
  rw [flatNeckDensity_eq_of_swap_small τ A₁ A₂ h4, endCutoff_log_one hz,
    cappedDensity'_outer a δ hz, hA]
  ring

/-- Fibre = convex-capped base on the flat collar `max(4|τ|, √2 δ) ≤ |z| ≤ ¼`. -/
theorem flatNeckDensity_eq_cappedDensity'_of_inner (τ : Parameter) (A₁ A₂ a : ℂ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) {z : ℂ} (hτ : 4 * ‖τ.value‖ ≤ ‖z‖) (hδz : 2 * δ ^ 2 ≤ ‖z‖ ^ 2)
    (hz : ‖z‖ ≤ 1 / 4) :
    flatNeckDensity τ A₁ A₂ z = cappedDensity' a δ z := by
  have hz0 : 0 < ‖z‖ := by nlinarith [pow_pos hδ 2, norm_nonneg z]
  have h16 : ‖z‖ ^ 2 ≤ 1 / 16 := by nlinarith
  rw [flatNeckDensity_eq_of_swap_small τ A₁ A₂ hτ, endCutoff_log_zero hz0 hz,
    cappedDensity'_cylinder a hδ hδz h16]
  ring

/-- **The mismatch on the band.** On `|z| ≥ max(4|τ|, √2 δ)` with matched background,
`flatNeckDensity - cappedDensity' = (endCutoff (log |z|) - outerCut z) · (A₁ z - |z|⁻²)`:
the fibre and the convex-capped base agree at `z` iff the two cutoffs agree there or the
background is already flat there. -/
theorem flatNeckDensity_sub_cappedDensity' (τ : Parameter) {A₁ A₂ a : ℂ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {z : ℂ} (hA : A₁ z = a z) (hτ : 4 * ‖τ.value‖ ≤ ‖z‖)
    (hδz : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) :
    flatNeckDensity τ A₁ A₂ z - cappedDensity' a δ z =
      (endCutoff (Real.log ‖z‖) - outerCut z) * (A₁ z - (‖z‖ ^ 2)⁻¹) := by
  rw [flatNeckDensity_eq_of_swap_small τ A₁ A₂ hτ, cappedDensity', capProfile'_cylinder hδ hδz,
    hA]
  ring

/-! ### The matched capped density -/

/-- The fibre's end cutoff `endCutoff (log |z|)`, extended by `0` across `|z| ≤ ¼` (so that it
is also `0`, not `endCutoff (log 0)`, at the puncture `z = 0`). -/
def logCut (z : ℂ) : ℝ := if ‖z‖ ≤ 1 / 4 then 0 else endCutoff (Real.log ‖z‖)

theorem logCut_eq {z : ℂ} (hz : z ≠ 0) : logCut z = endCutoff (Real.log ‖z‖) := by
  unfold logCut
  split_ifs with h
  · exact (endCutoff_log_zero (norm_pos_iff.2 hz) h).symm
  · rfl

theorem logCut_inner {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : logCut z = 0 := if_pos hz

theorem logCut_outer {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) : logCut z = 1 := by
  rw [logCut_eq (norm_pos_iff.1 (by linarith)), endCutoff_log_one hz]

theorem logCut_mem (z : ℂ) : 0 ≤ logCut z ∧ logCut z ≤ 1 := by
  unfold logCut
  split_ifs
  · norm_num
  · exact ⟨endCutoff_nonneg _, endCutoff_le_one _⟩

theorem logCut_contDiff : ContDiff ℝ ∞ logCut := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < 1 / 4
  · have hev : logCut =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact logCut_inner (le_of_lt hw)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hev : logCut =ᶠ[𝓝 z] fun w => endCutoff (Real.log ‖w‖) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact logCut_eq hw
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact endCutoff_smooth.contDiffAt.comp z
      ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz0)).comp z (contDiffAt_norm ℝ hz0))

/-- **The matched capped density**: the convex cap glued in with the fibre's own end cutoff
`endCutoff (log |z|)` (instead of `outerCut`). -/
def matchedCappedDensity (a : ℂ → ℝ) (δ : ℝ) (z : ℂ) : ℝ :=
  logCut z * a z + (1 - logCut z) * capProfile' δ z

theorem matchedCappedDensity_outer (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    matchedCappedDensity a δ z = a z := by
  simp [matchedCappedDensity, logCut_outer hz]

/-- On `|z| ≤ ¼` it is exactly the convex cap profile (as `cappedDensity'`). -/
theorem matchedCappedDensity_inner (a : ℂ → ℝ) (δ : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    matchedCappedDensity a δ z = capProfile' δ z := by
  simp [matchedCappedDensity, logCut_inner hz]

/-- It agrees with `cappedDensity'` on `|z| ≤ ¼` and on `|z| ≥ ½`. -/
theorem matchedCappedDensity_eq_cappedDensity' (a : ℂ → ℝ) (δ : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4 ∨ (1 / 2 : ℝ) ≤ ‖z‖) :
    matchedCappedDensity a δ z = cappedDensity' a δ z := by
  rcases hz with hz | hz
  · rw [matchedCappedDensity_inner a δ hz, cappedDensity'_inner a δ (by nlinarith [norm_nonneg z])]
  · rw [matchedCappedDensity_outer a δ hz, cappedDensity'_outer a δ hz]

theorem matchedCappedDensity_pos (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (ha : 0 < a z) :
    0 < matchedCappedDensity a δ z := by
  have h := convex_pair_pos (logCut_mem z).1 (logCut_mem z).2 (capProfile'_pos hδ z) ha
  unfold matchedCappedDensity
  linarith

/-- Smooth wherever the background is. -/
theorem matchedCappedDensity_contDiffOn {a : ℂ → ℝ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ}
    (ha : ContDiffOn ℝ ∞ a U) : ContDiffOn ℝ ∞ (matchedCappedDensity a δ) U :=
  (logCut_contDiff.contDiffOn.mul ha).add
    ((contDiffOn_const.sub logCut_contDiff.contDiffOn).mul (capProfile'_contDiff hδ).contDiffOn)

/-- **Fibre = matched capped base on the whole exterior collar.** With matched background
(`A₁ = a` at `z`), on `max(4|τ|, √2 δ) ≤ |z|` the flat-neck fibre density and the matched capped
density coincide. Hence, cutting at any `r₀` with `max(4|τ|, √2 δ) ≤ r₀ ≤ ¼`, the exterior
`X° ⊃ {r₀ ≤ |z| < 1}` carries the same metric in the fibre and in the matched capped base. -/
theorem flatNeckDensity_eq_matchedCappedDensity (τ : Parameter) {A₁ A₂ a : ℂ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {z : ℂ} (hA : A₁ z = a z) (hτ : 4 * ‖τ.value‖ ≤ ‖z‖)
    (hδz : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) :
    flatNeckDensity τ A₁ A₂ z = matchedCappedDensity a δ z := by
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hδz; nlinarith [pow_pos hδ 2]
  rw [flatNeckDensity_eq_of_swap_small τ A₁ A₂ hτ, matchedCappedDensity,
    capProfile'_cylinder hδ hδz, hA, logCut_eq hz0]
  ring

/-- On the flat collar the common density is exactly `|z|⁻²` (cut circles in the exact
cylinder), as needed for the explicit annulus/cap mode analysis. -/
theorem matchedCappedDensity_cylinder (a : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hδz : 2 * δ ^ 2 ≤ ‖z‖ ^ 2) (hz : ‖z‖ ≤ 1 / 4) :
    matchedCappedDensity a δ z = (‖z‖ ^ 2)⁻¹ := by
  rw [matchedCappedDensity_inner a δ hz, capProfile'_cylinder hδ hδz]

end ArithCoh.Jorgenson.Gluing.DirichletCancel
