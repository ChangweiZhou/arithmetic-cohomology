module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith

/-! Source-level quantitative row remainder bound. The finite monotone sum-integral
comparison is passed to the genuine infinite sum and improper integral. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

theorem monotoneRowError_bound (f : ℝ → ℝ)
    (ha : AntitoneOn f (Ici 0))
    (hi : IntegrableOn f (Ioi 0))
    (hs : Summable (fun n : ℕ => f ((n : ℝ) + 1))) :
    |f 0 + 2 * (∑' n : ℕ, f ((n : ℝ) + 1)) -
      2 * (∫ x : ℝ in Ioi 0, f x)| ≤ f 0 := by
  have hs0 : Summable (fun n : ℕ => f (n : ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hi
    tendsto_natCast_atTop_atTop
  have hlow : (∑' n : ℕ, f ((n : ℝ) + 1)) ≤ ∫ x : ℝ in Ioi 0, f x := by
    apply le_of_tendsto_of_tendsto hs.hasSum.tendsto_sum_nat ht
    filter_upwards with N
    have h := (ha.mono (show Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0 from
      fun x hx => hx.1)).sum_le_integral (a := N)
    simpa only [zero_add, Nat.cast_add, Nat.cast_one] using h
  have hupp : (∫ x : ℝ in Ioi 0, f x) ≤ f 0 + ∑' n : ℕ, f ((n : ℝ) + 1) := by
    have h : (∫ x : ℝ in Ioi 0, f x) ≤ ∑' n : ℕ, f (n : ℝ) := by
      apply le_of_tendsto_of_tendsto ht hs0.hasSum.tendsto_sum_nat
      filter_upwards with N
      have h := (ha.mono (show Icc (0 : ℝ) (0 + (N : ℝ)) ⊆ Ici 0 from
        fun x hx => hx.1)).integral_le_sum (a := N)
      simpa only [zero_add] using h
    simpa only [hs0.tsum_eq_zero_add, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ArithCoh.Jorgenson.ForwardKronecker
