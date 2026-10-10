import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicHodgeCompactness

/-- Continuous logarithmic frame orders on a compact parameter set admit
an integral bound. Continuity of the actual stable model metric is not assumed
implicitly: it must be supplied when applying this theorem. -/
theorem compact_log_order_bound {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ) (hf : ContinuousOn f K) :
    ∃ M : ℕ, ∀ x ∈ K, |f x| ≤ 3 * (M : ℝ) * Real.log 2 := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.abs
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (B / (3 * Real.log (2 : ℝ)))
  refine ⟨M, fun x hx => ?_⟩
  have hb : |f x| ≤ B := hB ⟨x, hx, rfl⟩
  have hm : B ≤ (M : ℝ) * (3 * Real.log 2) := (div_le_iff₀ (by positivity)).mp hM
  nlinarith

/-- Two compact charts produce one common integral bound. -/
theorem two_chart_uniform_bound {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (L : Set Y) (hK : IsCompact K) (hL : IsCompact L)
    (f : X → ℝ) (g : Y → ℝ) (hf : ContinuousOn f K) (hg : ContinuousOn g L) :
    ∃ M : ℕ, (∀ x ∈ K, |f x| ≤ 3 * (M : ℝ) * Real.log 2) ∧
      (∀ y ∈ L, |g y| ≤ 3 * (M : ℝ) * Real.log 2) := by
  obtain ⟨m, hm⟩ := compact_log_order_bound K hK f hf
  obtain ⟨n, hn⟩ := compact_log_order_bound L hL g hg
  refine ⟨m+n, ?_, ?_⟩
  · intro x hx
    have := hm x hx
    have hl : 0 ≤ Real.log (2 : ℝ) := le_of_lt (Real.log_pos (by norm_num))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro y hy
    have := hn y hy
    have hl : 0 ≤ Real.log (2 : ℝ) := le_of_lt (Real.log_pos (by norm_num))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Three logarithmic elementary-divisor bounds imply the determinant bound.
The actual lattice comparison must provide these three entries. -/
theorem rank_three_determinant_bound (r₁ r₂ r₃ B : ℝ)
    (h₁ : |r₁| ≤ B) (h₂ : |r₂| ≤ B) (h₃ : |r₃| ≤ B) :
    |r₁+r₂+r₃| ≤ 3*B := by
  calc
    |r₁+r₂+r₃| ≤ |r₁+r₂|+|r₃| := abs_add_le _ _
    _ ≤ (|r₁|+|r₂|)+|r₃| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3*B := by linarith

/-- A genuine chart comparison transports the compact bounds to every parameter.
The cover and the equality with actual stable Hodge orders are explicit inputs. -/
theorem covered_dyadic_correction_bound {X Y P : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (L : Set Y) (hK : IsCompact K) (hL : IsCompact L)
    (f : X → ℝ) (g : Y → ℝ) (hf : ContinuousOn f K) (hg : ContinuousOn g L)
    (kappa : P → ℝ)
    (cover : ∀ p, (∃ x ∈ K, kappa p = f x) ∨ (∃ y ∈ L, kappa p = g y)) :
    ∃ M : ℕ, ∀ p, |kappa p| ≤ 3*(M : ℝ)*Real.log 2 := by
  obtain ⟨M, hm, hn⟩ := two_chart_uniform_bound K L hK hL f g hf hg
  refine ⟨M, fun p => ?_⟩
  rcases cover p with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
  · rw [he]; exact hm x hx
  · rw [he]; exact hn y hy

end ArithCoh.Parshin.DyadicHodgeCompactness
