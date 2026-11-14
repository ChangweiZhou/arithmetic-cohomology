module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import RequestProject.Jorgenson.Degeneration.PlumbingFamily
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric

/-!
# Tower gluing (N4): the radial cut-off in the pure neck

For a plumbing parameter `τ` and a function `ψ` on the neck `|τ| < |z| < 1`, the function
`(1 - χ) ψ` (with `χ = 1` near the circle `|z| = c` in the pure neck and `χ = 0` off the band
`4|τ| < |z| < 1/4`) is split at `|z| = c` into

* `capOuter τ ψ` on the unit disk of the first coordinate: `(1 - χ) ψ` for `|z| > c`, `0` else;
* `capInner τ ψ` on the unit disk of the second coordinate `u = τ/z`: `(1 - χ) ψ (τ/u)` for
  `|u| > |τ|/c`, `0` else.

Both are `C^∞` on the unit disk (`contDiffAt_capOuter`, `contDiffAt_capInner`) and agree with
`ψ` (resp. `ψ (τ/·)`) on the overlap annuli `1/4 < |·|`.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology ContDiff

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerGlue

open ArithCoh.Jorgenson.Degeneration.Plumbing

variable (τ : Parameter)

/-- `4|τ|`. -/
def lowR : ℝ := 4 * ‖τ.value‖

/-- The half-width of the band. -/
def bandW : ℝ := (1 / 4 - lowR τ) / 2

/-- The centre `c` of the band. -/
def bandC : ℝ := lowR τ + bandW τ

theorem lowR_nonneg : 0 ≤ lowR τ := by unfold lowR; positivity

theorem lowR_lt : lowR τ < 1 / 4 := by unfold lowR; linarith [τ.small]

theorem bandW_pos : 0 < bandW τ := by unfold bandW; linarith [lowR_lt τ]

theorem bandC_pos : 0 < bandC τ := by unfold bandC; linarith [lowR_nonneg τ, bandW_pos τ]

theorem bandC_add : bandC τ + bandW τ = 1 / 4 := by unfold bandC bandW; ring

theorem bandC_sub : bandC τ - bandW τ = lowR τ := by unfold bandC; ring

theorem norm_lt_bandC : ‖τ.value‖ < bandC τ - bandW τ / 2 := by
  have h0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have := bandC_sub τ
  have := bandW_pos τ
  unfold lowR at *
  linarith

/-- The radial bump: `1` on `|r - c| ≤ w/2`, supported in `|r - c| < w`. -/
def bandBump : ContDiffBump (bandC τ) := ⟨bandW τ / 2, bandW τ, by linarith [bandW_pos τ],
  by linarith [bandW_pos τ]⟩

/-- The cut-off `χ(z) = bump(|z|)`. -/
def chiN (z : ℂ) : ℝ := bandBump τ ‖z‖

theorem chiN_one {z : ℂ} (h : |‖z‖ - bandC τ| ≤ bandW τ / 2) : chiN τ z = 1 :=
  (bandBump τ).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq]; exact h)

theorem chiN_zero {z : ℂ} (h : bandW τ ≤ |‖z‖ - bandC τ|) : chiN τ z = 0 :=
  (bandBump τ).zero_of_le_dist (by rw [Real.dist_eq]; exact h)

theorem chiN_zero_of_quarter_lt {z : ℂ} (h : 1 / 4 < ‖z‖) : chiN τ z = 0 := by
  apply chiN_zero
  rw [abs_of_pos (by linarith [bandC_add τ, bandW_pos τ])]
  linarith [bandC_add τ]

theorem chiN_zero_of_lt_lowR {z : ℂ} (h : ‖z‖ < lowR τ) : chiN τ z = 0 := by
  apply chiN_zero
  rw [abs_of_neg (by linarith [bandC_sub τ, bandW_pos τ])]
  linarith [bandC_sub τ]

theorem contDiffAt_chiN {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (chiN τ) z :=
  ((bandBump τ).contDiff.contDiffAt).comp z (contDiffAt_norm ℝ hz)

variable (ψ : ℂ → ℝ)

/-- `(1 - χ) ψ`. -/
def cutN (z : ℂ) : ℝ := (1 - chiN τ z) * ψ z

/-- The outer piece, on the unit disk of the first coordinate. -/
def capOuter (z : ℂ) : ℝ := if bandC τ < ‖z‖ then cutN τ ψ z else 0

/-- The inner piece, on the unit disk of the second coordinate `u = τ/z`. -/
def capInner (u : ℂ) : ℝ := if ‖τ.value‖ / bandC τ < ‖u‖ then cutN τ ψ (τ.value / u) else 0

theorem cutN_eq_zero {z : ℂ} (h : |‖z‖ - bandC τ| ≤ bandW τ / 2) : cutN τ ψ z = 0 := by
  rw [cutN, chiN_one τ h, sub_self, zero_mul]

theorem capOuter_zero : capOuter τ ψ 0 = 0 := by
  simp [capOuter, (bandC_pos τ).not_gt]

theorem capInner_zero : capInner τ ψ 0 = 0 := by
  have : ¬ (‖τ.value‖ / bandC τ < ‖(0 : ℂ)‖) := by
    rw [norm_zero, not_lt]; exact div_nonneg (norm_nonneg _) (bandC_pos τ).le
  simp only [capInner, this, if_false]

variable {τ ψ}

/-- `ψ` is `C^∞` on the neck. -/
def NeckSmooth (τ : Parameter) (ψ : ℂ → ℝ) : Prop := ContDiffOn ℝ ∞ ψ (τ.neck : Set ℂ)

theorem contDiffAt_cutN (hψ : NeckSmooth τ ψ) {z : ℂ} (hz : z ∈ (τ.neck : Set ℂ)) :
    ContDiffAt ℝ ∞ (cutN τ ψ) z := by
  have hz0 : z ≠ 0 := neck_ne_zero τ ⟨z, hz⟩
  exact (contDiffAt_const.sub (contDiffAt_chiN τ hz0)).mul
    (hψ.contDiffAt (τ.neck.isOpen.mem_nhds hz))

theorem contDiffAt_capOuter (hψ : NeckSmooth τ ψ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (capOuter τ ψ) z := by
  have hw := bandW_pos τ
  by_cases hc : ‖z‖ ≤ bandC τ + bandW τ / 4
  · -- near `z`, the function vanishes
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hopen : IsOpen {w : ℂ | ‖w‖ < bandC τ + bandW τ / 2} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds (show ‖z‖ < bandC τ + bandW τ / 2 by linarith)] with w hw'
    simp only [capOuter]
    split_ifs with h
    · refine cutN_eq_zero τ ψ ?_
      rw [abs_le]; constructor <;> linarith [hw']
    · rfl
  · push_neg at hc
    have hz' : z ∈ (τ.neck : Set ℂ) := by
      refine ⟨?_, hz⟩
      linarith [norm_lt_bandC τ]
    apply (contDiffAt_cutN hψ hz').congr_of_eventuallyEq
    have hopen : IsOpen {w : ℂ | bandC τ < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (show bandC τ < ‖z‖ by linarith)] with w hw'
    simp only [capOuter, if_pos hw']

theorem contDiffAt_capInner (hψ : NeckSmooth τ ψ) {u : ℂ} (hu : ‖u‖ < 1) :
    ContDiffAt ℝ ∞ (capInner τ ψ) u := by
  have hw := bandW_pos τ
  have hc0 := bandC_pos τ
  have ht0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hlow := norm_lt_bandC τ
  set c := bandC τ
  set W := bandW τ
  by_cases hc : ‖u‖ * (c - W / 4) ≤ ‖τ.value‖
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hopen : IsOpen {w : ℂ | ‖w‖ * (c - W / 2) < ‖τ.value‖} :=
      isOpen_lt (continuous_norm.mul continuous_const) continuous_const
    have hz : ‖u‖ * (c - W / 2) < ‖τ.value‖ := by
      have : ‖u‖ * (c - W / 2) ≤ ‖u‖ * (c - W / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0, zero_mul]; exact ht0
      · have : ‖u‖ * (c - W / 2) < ‖u‖ * (c - W / 4) :=
          mul_lt_mul_of_pos_left (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0))
        linarith
    filter_upwards [hopen.mem_nhds hz] with w hw'
    simp only [capInner]
    split_ifs with h
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_lt (div_nonneg ht0.le hc0.le) h
      refine cutN_eq_zero τ ψ ?_
      rw [norm_div, abs_le]
      have h1 : ‖τ.value‖ / ‖w‖ < c := by
        rw [div_lt_iff₀ hwpos]; rw [div_lt_iff₀ hc0] at h; linarith
      have h2 : c - W / 2 < ‖τ.value‖ / ‖w‖ := by
        rw [lt_div_iff₀ hwpos]; linarith [hw']
      constructor <;> linarith
    · rfl
  · push_neg at hc
    have hu0 : 0 < ‖u‖ := by
      by_contra h
      push_neg at h
      have : ‖u‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [this, zero_mul] at hc
      linarith
    have hune : u ≠ 0 := norm_pos_iff.mp hu0
    have hneck : τ.value / u ∈ (τ.neck : Set ℂ) := by
      change ‖τ.value‖ < ‖τ.value / u‖ ∧ ‖τ.value / u‖ < 1
      rw [norm_div]
      constructor
      · rw [lt_div_iff₀ hu0]; nlinarith
      · have : c - W / 4 < 1 := by linarith [bandC_add τ]
        rw [div_lt_iff₀ hu0]; nlinarith
    have hsw : ContDiffAt ℝ ∞ (fun w : ℂ => τ.value / w) u := by
      have h : ContDiffAt ℂ ∞ (fun w : ℂ => τ.value / w) u :=
        (contDiffAt_const (c := τ.value)).div contDiffAt_id hune
      exact h.restrict_scalars ℝ
    apply ((contDiffAt_cutN hψ hneck).comp u hsw).congr_of_eventuallyEq
    have hopen : IsOpen {w : ℂ | ‖τ.value‖ / c < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hz : ‖τ.value‖ / c < ‖u‖ := by
      rw [div_lt_iff₀ hc0]; nlinarith
    filter_upwards [hopen.mem_nhds hz] with w hw'
    simp only [capInner, Function.comp_apply]
    rw [if_pos (show ‖τ.value‖ / bandC τ < ‖w‖ from hw')]

theorem capOuter_eventuallyEq {z : ℂ} (hz : 1 / 4 < ‖z‖) : capOuter τ ψ =ᶠ[𝓝 z] ψ := by
  have hopen : IsOpen {w : ℂ | 1 / 4 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hz] with w hw
  have hw' : bandC τ < ‖w‖ := by linarith [bandC_add τ, bandW_pos τ, hw]
  simp only [capOuter, if_pos hw', cutN, chiN_zero_of_quarter_lt τ hw, sub_zero, one_mul]

theorem capInner_eventuallyEq {u : ℂ} (hu : 1 / 4 < ‖u‖) :
    capInner τ ψ =ᶠ[𝓝 u] fun w => ψ (τ.value / w) := by
  have hopen : IsOpen {w : ℂ | 1 / 4 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have ht0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  filter_upwards [hopen.mem_nhds hu] with w hw
  have hw0 : 0 < ‖w‖ := by linarith [hw]
  have h1 : ‖τ.value‖ / bandC τ < ‖w‖ := by
    rw [div_lt_iff₀ (bandC_pos τ)]
    have h4 : 4 * ‖τ.value‖ < bandC τ := by
      have := bandC_sub τ; have := bandW_pos τ; unfold lowR at *; linarith
    nlinarith [hw]
  have h2 : ‖τ.value / w‖ < lowR τ := by
    rw [norm_div, div_lt_iff₀ hw0, lowR]
    nlinarith [hw]
  simp only [capInner, if_pos h1, cutN, chiN_zero_of_lt_lowR τ h2, sub_zero, one_mul]

end ArithCoh.Jorgenson.Degeneration.TowerGlue
