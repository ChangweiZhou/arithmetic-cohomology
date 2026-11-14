module
public import RequestProject.Jorgenson.Degeneration.SpinHeatGeneratorMultiplier
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Length-independent first Laplacian heat multiplier estimate -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem heatGeneratorMultiplier_bounds {t x : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ heatInverseResolventMultiplier t x - heatResolventMultiplier t x ∧
      heatInverseResolventMultiplier t x - heatResolventMultiplier t x ≤ Real.exp (-1) / t := by
  by_cases hp : 0 < x
  · have hy : 0 ≤ 1 / x - 1 := sub_nonneg.mpr
      ((le_div_iff₀ hp).mpr (by simpa using hx1))
    have he : heatInverseResolventMultiplier t x - heatResolventMultiplier t x =
        (1 / x - 1) * Real.exp (-t * (1 / x - 1)) := by
      simp only [heatInverseResolventMultiplier, heatResolventMultiplier, if_pos hp, one_div]
      ring
    rw [he]
    refine ⟨mul_nonneg hy (Real.exp_pos _).le, ?_⟩
    apply (le_div_iff₀ ht).mpr
    have hh := Real.mul_exp_neg_le_exp_neg_one (t * (1 / x - 1))
    convert hh using 1 <;> ring
  · have hz : x = 0 := le_antisymm (le_of_not_gt hp) hx
    simp only [hz, heatInverseResolventMultiplier, heatResolventMultiplier, lt_self_iff_false,
      if_false, mul_zero, sub_self]
    exact ⟨le_rfl, (div_pos (Real.exp_pos _) ht).le⟩

end ArithCoh.Jorgenson.Degeneration.Spin
