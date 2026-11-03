import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Exact witness deductions from iteration XXXVI. The witness estimate and
Noether normalization are explicit inputs, not new axioms or geometric realizations. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtySix

theorem thick_absorption {e E thick delta absdelta fieldCost beta a b c d genusCost : ℝ}
    (hw : e ≤ 12 * E - thick - delta + genusCost)
    (hdelta : -delta ≤ absdelta)
    (hE : E ≤ beta * e + a * thick + b * absdelta + c * fieldCost + d)
    (hbeta : beta < 1 / 12) :
    e ≤ ((12 * a - 1) * thick + (12 * b + 1) * absdelta +
      12 * c * fieldCost + 12 * d + genusCost) / (1 - 12 * beta) := by
  have hp : 0 < 1 - 12 * beta := by linarith
  apply (le_div_iff₀ hp).mpr
  nlinarith

theorem conductor_sensitive {e E thick delta absdelta reduced fieldCost A B C D genusCost : ℝ}
    (hw : e ≤ 12 * E - thick - delta + genusCost)
    (hdelta : -delta ≤ absdelta)
    (hnet : 12 * E - thick ≤ A * reduced + (B - 1) * absdelta + C * fieldCost + D) :
    e ≤ A * reduced + B * absdelta + C * fieldCost + D + genusCost := by
  linarith

theorem witness_net_lower {e E thick delta genusCost : ℝ}
    (hw : e ≤ 12 * E - thick - delta + genusCost) :
    e + delta - genusCost ≤ 12 * E - thick := by linarith

/-- No universal thick-to-reduced bound follows merely from nonnegative costs. -/
theorem thick_not_controlled_by_reduced (A B : ℝ) :
    ∃ thick reduced : ℝ, 0 ≤ thick ∧ 0 ≤ reduced ∧ A * reduced + B < thick := by
  refine ⟨max B 0 + 1, 0, ?_, le_rfl, ?_⟩
  · positivity
  · simp only [mul_zero, zero_add]
    exact lt_of_le_of_lt (le_max_left B 0) (lt_add_one (max B 0))

theorem horikawa_defect {lambda delta0 delta1 H kappa : ℝ}
    (hH : H = 9 * lambda - delta0 - 3 * delta1)
    (hk : kappa = 12 * lambda - delta0 - delta1) :
    kappa - 3 * (delta0 + delta1) = (4 / 3) * (H - 2 * delta0) := by
  rw [hH, hk]
  ring

theorem horikawa_danger_iff {lambda delta0 delta1 H kappa : ℝ}
    (hH : H = 9 * lambda - delta0 - 3 * delta1)
    (hk : kappa = 12 * lambda - delta0 - delta1) :
    3 * (delta0 + delta1) < kappa ↔ 2 * delta0 < H := by
  have h := horikawa_defect hH hk
  constructor <;> intro h' <;> linarith

end ArithCoh.Parshin.IterationThirtySix
