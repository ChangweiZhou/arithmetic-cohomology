import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyOne

def mixedBudget (a b : ℝ) : ℝ := (a+b)/252 + min a b/9 - a*b/(7*(a+b))

theorem mixedBudget_square {a b : ℝ} (hs : a+b≠0) :
    mixedBudget a b = (5/2268:ℝ)*(a+b) +
      (a+b)/7*(min a b/(a+b)-1/9)^2 := by
  unfold mixedBudget
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    field_simp
    ring
  · rw [min_eq_right h]
    field_simp
    ring

theorem mixedBudget_lower {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (5/2268:ℝ)*(a+b) ≤ mixedBudget a b := by
  rw [mixedBudget_square (by linarith)]
  have h : 0 ≤ (a+b)/7*(min a b/(a+b)-1/9)^2 := by positivity
  linarith

/-- Conditional geometric transfer: the actual graph lambda formula and
primitive-section order lower bound are retained as inputs. -/
theorem mixed_order_budget {a b order lambda : ℝ} (ha : 0<a) (hb : 0<b)
    (ho : 2*min a b+2*(a+b) ≤ order)
    (hl : lambda=3*(a+b)/28+a*b/(7*(a+b))) :
    (5/2268:ℝ)*(a+b) ≤ order/18-lambda := by
  have h := mixedBudget_lower ha hb
  unfold mixedBudget at h
  rw [hl]
  linarith

/-- The constant is attained by positive thicknesses in ratio one to eight. -/
theorem mixedBudget_sharp : mixedBudget 1 8 = (5/2268:ℝ)*(1+8) := by
  norm_num [mixedBudget]

end ArithCoh.Parshin.IterationThirtyOne
