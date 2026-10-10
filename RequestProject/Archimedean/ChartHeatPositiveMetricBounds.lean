module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sets.Opens

/-! Fresh compact positivity producer for the actual chart metric. No uniform
lower bound is supplied as a hypothesis. No prior receipt is inherited. -/

@[expose] public noncomputable section

open TopologicalSpace Set

namespace ArithCoh.Archimedean

theorem exists_positive_chart_weight_bounds {Ω : Opens ℂ} {f : ℂ → ℝ}
    (hf : ContinuousOn f Ω) (hpos : ∀ z ∈ Ω, 0 < f z)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a > 0, ∃ b, a ≤ b ∧ ∀ z ∈ K, a ≤ f z ∧ f z ≤ b := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne (hf.mono hKΩ)
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne (hf.mono hKΩ)
    have hmin' := isMinOn_iff.mp hmin
    have hmax' := isMaxOn_iff.mp hmax
    exact ⟨f x, hpos x (hKΩ hx), f y, hmin' y hy,
      fun z hz => ⟨hmin' z hz, hmax' z hz⟩⟩
  · refine ⟨1, zero_lt_one, 1, le_rfl, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

end ArithCoh.Archimedean
