module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Heat multipliers in the genuine resolvent spectral variable

For the already constructed cylinder resolvent R=(1+L)^-1, the scalar heat
multiplier is exp(-t*(1/x-1)). These are estimates for the next functional
calculus construction, not an asserted pointwise heat kernel.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def heatResolventMultiplier (t x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-t * (1 / x - 1)) else 0

theorem heatResolventMultiplier_bounds {t x : ℝ} (ht : 0 ≤ t)
    (_hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ heatResolventMultiplier t x ∧ heatResolventMultiplier t x ≤ 1 := by
  by_cases hp : 0 < x
  · rw [heatResolventMultiplier, if_pos hp]
    have hi : 1 ≤ 1 / x := (le_div_iff₀ hp).mpr (by simpa using hx1)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  · simp [heatResolventMultiplier, hp]

theorem heatResolventMultiplier_add (s t x : ℝ) :
    heatResolventMultiplier (s + t) x =
      heatResolventMultiplier s x * heatResolventMultiplier t x := by
  by_cases hp : 0 < x
  · simp only [heatResolventMultiplier, if_pos hp]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [heatResolventMultiplier, hp]

/-- The initial-value estimate on the dense original resolvent range is uniform in x. -/
theorem heatResolventMultiplier_weighted_error {t x : ℝ} (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x * (1 - heatResolventMultiplier t x) ∧
      x * (1 - heatResolventMultiplier t x) ≤ t := by
  have hb := heatResolventMultiplier_bounds ht hx hx1
  refine ⟨mul_nonneg hx (sub_nonneg.mpr hb.2), ?_⟩
  by_cases hp : 0 < x
  · rw [heatResolventMultiplier, if_pos hp]
    have he := Real.add_one_le_exp (-t * (1 / x - 1))
    have hlin : 1 - Real.exp (-t * (1 / x - 1)) ≤ t * (1 / x - 1) := by linarith
    have hm := mul_le_mul_of_nonneg_left hlin hx
    have ha : x * (t * (1 / x - 1)) = t * (1 - x) := by
      field_simp
    rw [ha] at hm
    exact hm.trans (by nlinarith)
  · have hz : x = 0 := le_antisymm (le_of_not_gt hp) hx
    simpa [hz] using ht

end ArithCoh.Jorgenson.Degeneration.Spin
