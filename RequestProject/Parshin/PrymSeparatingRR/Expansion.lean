import RequestProject.Parshin.PrymArakelovSeparating.LocalBudget
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

theorem expansion_const {X : Type*} (l : Filter X) (L : X → ℝ) (c : ℝ) :
    LogExpansion l L (fun _ => c) 0 0 := by
  exact ⟨‖c‖, norm_nonneg _, Filter.Eventually.of_forall (by intro x; simp)⟩

theorem expansion_congr {X : Type*} {l : Filter X} {L f g : X → ℝ} {a b : ℝ}
    (h : LogExpansion l L f a b) (he : f =ᶠ[l] g) : LogExpansion l L g a b := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, (hb.and he).mono (by intro x hx; simpa [← hx.2] using hx.1)⟩

/-- A finite packet preserves bounded errors, without a uniform bound over moduli. -/
theorem expansion_sum {I X : Type*} [Fintype I] {l : Filter X} {L : X → ℝ}
    {f : I → X → ℝ} {a b : I → ℝ} (h : ∀ i, LogExpansion l L (f i) (a i) (b i)) :
    LogExpansion l L (fun x => ∑ i, f i x) (∑ i, a i) (∑ i, b i) := by
  classical
  have hs : ∀ s : Finset I, LogExpansion l L (fun x => ∑ i ∈ s, f i x)
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using expansion_const l L 0
    | @insert i s hi ih => simpa [Finset.sum_insert, hi] using logExpansion_add (h i) ih
  simpa using hs Finset.univ

/-- Extending unit errors may be supplied by their bounded logarithms; no
parameter-dependent error is silently discarded. -/
theorem expansion_from_twelfth {X : Type*} {l : Filter X} {L f g e : X → ℝ}
    {a b : ℝ} (hg : LogExpansion l L g a b) (he : LogExpansion l L e 0 0)
    (h : ∀ᶠ x in l, 12 * f x = g x + e x) :
    LogExpansion l L f (a/12) (b/12) := by
  have ht := logExpansion_smul (logExpansion_add hg he) (1/12)
  norm_num at ht
  have ht' : LogExpansion l L (fun x => (1/12)*(g x+e x)) (a/12) (b/12) := by
    simpa [div_eq_mul_inv, mul_comm] using ht
  apply expansion_congr ht'
  filter_upwards [h] with x hx
  linarith

/-- Negative linear slope defeats every eventual constant lower bound. -/
theorem no_constant_lower {X : Type*} {l : Filter X} [l.NeBot] {L f : X → ℝ}
    {a b : ℝ} (hL : Tendsto L l atTop) (hf : LogExpansion l L f a b) (ha : a < 0)
    (c : ℝ) : ¬ ∀ᶠ x in l, c ≤ f x := by
  have ht := negative_ratio_tendsto_atBot hL (logExpansion_ratio hL hf) ha
  intro hc
  obtain ⟨x, hx, hy⟩ := (hc.and (ht.eventually (eventually_lt_atBot c))).exists
  exact (not_lt_of_ge hx) hy

end ArithCoh.Parshin.PrymSeparatingRR
