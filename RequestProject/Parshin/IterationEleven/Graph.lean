import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEleven

/-- The proposed two-edge genus-(1,1) graph cost. Identifying this
expression with a curve's analytic delta is a separate realization task. -/
def resistance (a b : ℝ) : ℝ := a*b/(a+b)
def epsilon (a b : ℝ) : ℝ := 2/9*(a+b)+4/3*resistance a b
def cost (a b : ℝ) : ℝ := a+b+epsilon a b

/-- Exact imbalance penalty, valid for every positive pair of lengths. -/
theorem balance_identity {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    14/9*(a+b)-cost a b = (a-b)^2/(3*(a+b)) := by
  unfold cost epsilon resistance
  have hs : a+b≠0 := ne_of_gt (add_pos ha hb)
  field_simp
  ring

theorem cost_le_balanced {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    cost a b ≤ 14/9*(a+b) := by
  have h := balance_identity ha hb
  have hn : 0 ≤ (a-b)^2/(3*(a+b)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem balanced_equality_iff {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    cost a b = 14/9*(a+b) ↔ a=b := by
  rw [eq_comm (a := cost a b), ← sub_eq_zero, balance_identity ha hb]
  have hd : 3*(a+b)≠0 := by positivity
  rw [div_eq_zero_iff]
  simp [hd, sub_eq_zero]

theorem saving_iff {a b : ℝ} (hs : a+b=3/2) :
    2-cost a b < 0 ↔ 1/8 < resistance a b := by
  unfold cost epsilon
  rw [hs]
  constructor <;> intro h <;> linarith

/-- Contact-order scaling assumes the covered edges have length m/4;
this theorem does not manufacture the stable model supplying those lengths. -/
theorem contact_order {m : ℝ} (hm : 0<m) :
    epsilon (m/4) (m/4)=5*m/18 ∧ cost (m/4) (m/4)=7*m/9 := by
  unfold cost epsilon resistance
  have hn : m≠0 := ne_of_gt hm
  constructor <;> field_simp <;> ring

theorem balanced_values :
    resistance (3/4) (3/4)=3/8 ∧
    epsilon (3/4) (3/4)=5/6 ∧ cost (3/4) (3/4)=7/3 := by
  norm_num [resistance, epsilon, cost]

end ArithCoh.Parshin.IterationEleven
