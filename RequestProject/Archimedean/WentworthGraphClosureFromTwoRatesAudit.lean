import RequestProject.Archimedean.WentworthGraphClosureFromTwoRates
import Mathlib.Tactic.NormNum

#print axioms ArithCoh.Archimedean.WentworthGraphClosure.mem_closure_of_two_sqrt_rates

open Filter
open scoped Topology

example : ((0, 0) : ℝ × ℝ) ∈ closure ({(0, 0)} : Set (ℝ × ℝ)) := by
  apply ArithCoh.Archimedean.WentworthGraphClosure.mem_closure_of_two_sqrt_rates
    ({(0, 0)} : Set (ℝ × ℝ)) 0 0 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  intro δ hδ hδ₀
  exact ⟨(0, 0), by simp, by simp, by simp⟩
