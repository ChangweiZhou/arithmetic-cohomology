import RequestProject.Parshin.IterationTwentySeven.CompactNorm
import RequestProject.Parshin.IterationThirty.DyadicSquare

/-! A single positive continuous section norm bounds both nonnegative parts of
its order. The stable section/order comparison is explicit input; no stable
stack, modular form, or arithmetic degree is asserted to be constructed here. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirty
variable {X : Type*} [TopologicalSpace X]

/-- Index and boundary are normalized by the same ramification degree. Their
nonnegativity prevents cancellation inside the total section order. -/
theorem compact_section_cost {K : Set X} (hK : IsCompact K)
    {norm : X → ℝ} (hc : ContinuousOn norm K) (hp : ∀ x∈K,0 < norm x)
    (index boundary ramification : X → ℝ) (logp : ℝ) (hl : 0 < logp)
    (he : ∀ x∈K,0 < ramification x)
    (hi : ∀ x∈K,0 ≤ index x) (hd : ∀ x∈K,0 ≤ boundary x)
    (comparison : ∀ x∈K,
      2*((index x+boundary x)/ramification x)*logp = -Real.log (norm x)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x∈K,
      0 ≤ index x/ramification x ∧ 0 ≤ boundary x/ramification x ∧
      (index x+boundary x)/ramification x ≤ C := by
  obtain ⟨B,hB,hbound⟩ := IterationTwentySeven.compact_positive_log_bound hK hc hp
  refine ⟨B/(2*logp),div_nonneg hB (by positivity),?_⟩
  intro x hx
  refine ⟨div_nonneg (hi x hx) (he x hx).le,
    div_nonneg (hd x hx) (he x hx).le,?_⟩
  apply (le_div_iff₀ (by positivity : 0 < 2*logp)).mpr
  have hb := neg_le_abs (Real.log (norm x))
  have hc' := comparison x hx
  nlinarith [hbound x hx]

/-- A bound on the sum gives separate bounds without assuming either of them. -/
theorem separate_cost_bounds {i d e C : ℝ} (hi : 0 ≤ i) (hd : 0 ≤ d)
    (he : 0 < e) (h : (i+d)/e ≤ C) : i/e ≤ C ∧ d/e ≤ C := by
  constructor  <;> apply le_trans _ h
  · exact (div_le_div_iff_of_pos_right he).mpr (by linarith)
  · exact (div_le_div_iff_of_pos_right he).mpr (by linarith)

/-- Uniformity on the actual compact dyadic parameter coset; identifying this
norm with primitive chi18 and the stable integral order remains geometric work. -/
theorem dyadic_section_cost {norm : ℤ_[2] → ℝ}
    (hc : ContinuousOn norm IterationTwentySeven.dyadicParameterSet)
    (hp : ∀ x∈IterationTwentySeven.dyadicParameterSet,0 < norm x)
    (index boundary ramification : ℤ_[2] → ℝ)
    (he : ∀ x∈IterationTwentySeven.dyadicParameterSet,0 < ramification x)
    (hi : ∀ x∈IterationTwentySeven.dyadicParameterSet,0 ≤ index x)
    (hd : ∀ x∈IterationTwentySeven.dyadicParameterSet,0 ≤ boundary x)
    (comparison : ∀ x∈IterationTwentySeven.dyadicParameterSet,
      2*((index x+boundary x)/ramification x)*Real.log 2 = -Real.log (norm x)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x∈IterationTwentySeven.dyadicParameterSet,
      0 ≤ index x/ramification x ∧ 0 ≤ boundary x/ramification x ∧
      (index x+boundary x)/ramification x ≤ C := by
  exact compact_section_cost IterationTwentySeven.dyadicParameterSet_compact hc hp
    index boundary ramification (Real.log 2) (Real.log_pos (by norm_num)) he hi hd comparison

end ArithCoh.Parshin.IterationThirty
