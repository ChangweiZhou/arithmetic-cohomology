module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Jorgenson §3: the proof of Theorem 3.13, a(g) = (1-g) a(0)

This module formalizes the argument of the paper's proof of Theorem 3.13 from
its cited/proved inputs, which are recorded as explicit hypotheses of a
`OneNodeDegeneration` datum:

* Theorem 1.2 along both families and on their normalizations,
* Theorem 3.11 (structure constants; no small eigenvalues for irreducible limits),
* Theorem 3.12 (S-determinants),
* Theorem 2.4 for each family, with pinching parameters τ_{i}(ℓ) related to the
  common hyperbolic length ℓ by Lemma 3.6.

The divergent theta terms ½ log(2π/(-log|τ_i|²)) are NOT assumed to cancel:
`loglog_difference_tendsto_zero` proves the cancellation from Lemma 3.6's
asymptotic ℓ/2π ~ 2π/(-log|τ|²) for both families.

Conclusions:
* `adjacent_difference` : a(g₁) - a(g₀) = a(g₁-1) - a(g₀-1)   (one node, n = 1);
* `theorem_3_13` : if such degenerations exist for (g, g-1), g ≥ 2, and a(1) = 0,
  then a(g) = (1-g) a(0) for every g.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.GenusLaw

/-- Lemma 3.6 consequence used in (3.5): if both families satisfy
`x_i(ℓ)/ℓ → 1/(2π)` with `x_i = 2π/(-log|τ_i|²)`, the difference of the
divergent terms ½ log x_i tends to zero. -/
theorem loglog_difference_tendsto_zero {α : Type*} {F : Filter α}
    (ℓ x₁ x₀ : α → ℝ) (c : ℝ) (hc : 0 < c)
    (hℓ : ∀ᶠ t in F, 0 < ℓ t)
    (h₁ : Tendsto (fun t => x₁ t / ℓ t) F (𝓝 c))
    (h₀ : Tendsto (fun t => x₀ t / ℓ t) F (𝓝 c)) :
    Tendsto (fun t => Real.log (x₁ t) / 2 - Real.log (x₀ t) / 2) F (𝓝 0) := by
  have hq : Tendsto (fun t => (x₁ t / ℓ t) / (x₀ t / ℓ t)) F (𝓝 (c / c)) :=
    h₁.div h₀ hc.ne'
  rw [div_self hc.ne'] at hq
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  rw [Real.log_one] at hlog
  have hpos₁ : ∀ᶠ t in F, 0 < x₁ t / ℓ t := h₁.eventually (lt_mem_nhds hc)
  have hpos₀ : ∀ᶠ t in F, 0 < x₀ t / ℓ t := h₀.eventually (lt_mem_nhds hc)
  have := hlog.div_const 2
  rw [zero_div] at this
  refine this.congr' ?_
  filter_upwards [hℓ, hpos₁, hpos₀] with t ht h1 h0
  have hx1 : 0 < x₁ t := by
    have := mul_pos h1 ht; rwa [div_mul_cancel₀ _ ht.ne'] at this
  have hx0 : 0 < x₀ t := by
    have := mul_pos h0 ht; rwa [div_mul_cancel₀ _ ht.ne'] at this
  simp only [Function.comp_apply]
  rw [div_div_div_cancel_right₀ ht.ne', Real.log_div hx1.ne' hx0.ne']
  ring

/-- A pair of one-node degenerating families of genera g₁ and g₀ that
degenerate at the same rate to irreducible one-node curves, with all inputs of
the paper's proof of Theorem 3.13 recorded explicitly. `A` is Deligne's
constant as a function of the genus. -/
structure OneNodeDegeneration (A : ℕ → ℝ) (g₁ g₀ : ℕ) where
  /-- parameter space of the pinching length ℓ → 0 -/
  α : Type
  F : Filter α
  neBot : F.NeBot
  /-- hyperbolic length of the pinching geodesic -/
  ℓ : α → ℝ
  ℓ_pos : ∀ᶠ t in F, 0 < ℓ t
  /-- log det Δ_S, structure constant c_Δ, and the theta-norm term
  -log‖θ‖²(0,Ω) along the families (i = 1, 0) -/
  logDetS₁ : α → ℝ
  logDetS₀ : α → ℝ
  c₁ : α → ℝ
  c₀ : α → ℝ
  theta₁ : α → ℝ
  theta₀ : α → ℝ
  /-- the same quantities on the normalizations X₁', X₀' (genera g₁-1, g₀-1) -/
  logDetS₁' : ℝ
  logDetS₀' : ℝ
  c₁' : ℝ
  c₀' : ℝ
  theta₁' : ℝ
  theta₀' : ℝ
  /-- Theorem 1.2 along the families -/
  thm12_family₁ : ∀ᶠ t in F, A g₁ / 4 = logDetS₁ t + c₁ t / 2 + theta₁ t
  thm12_family₀ : ∀ᶠ t in F, A g₀ / 4 = logDetS₀ t + c₀ t / 2 + theta₀ t
  /-- Theorem 1.2 on the normalizations -/
  thm12_normal₁ : A (g₁ - 1) / 4 = logDetS₁' + c₁' / 2 + theta₁'
  thm12_normal₀ : A (g₀ - 1) / 4 = logDetS₀' + c₀' / 2 + theta₀'
  /-- Theorem 3.12 -/
  thm312 : Tendsto (fun t => logDetS₁ t - logDetS₀ t) F (𝓝 (logDetS₁' - logDetS₀'))
  /-- Theorem 3.11, with no small eigenvalues approaching zero -/
  thm311 : Tendsto (fun t => c₁ t - c₀ t) F (𝓝 (c₁' - c₀'))
  /-- Theorem 2.4 for each family: theta_i = ½ log x_i + ½ log 2 + theta_i' + o(1),
  where x_i = 2π/(-log|τ_i|²) (`Theta.OneNodePeriods.theorem_2_4`; the printed
  constant log 2 is corrected to ½ log 2, and it cancels here) -/
  x₁ : α → ℝ
  x₀ : α → ℝ
  thm24₁ : Tendsto (fun t => theta₁ t - (Real.log (x₁ t) / 2 + Real.log 2 / 2 + theta₁')) F (𝓝 0)
  thm24₀ : Tendsto (fun t => theta₀ t - (Real.log (x₀ t) / 2 + Real.log 2 / 2 + theta₀')) F (𝓝 0)
  /-- Lemma 3.6 for each family, same rate ℓ -/
  lemma36₁ : Tendsto (fun t => x₁ t / ℓ t) F (𝓝 (1 / (2 * Real.pi)))
  lemma36₀ : Tendsto (fun t => x₀ t / ℓ t) F (𝓝 (1 / (2 * Real.pi)))

namespace OneNodeDegeneration

variable {A : ℕ → ℝ} {g₁ g₀ : ℕ} (D : OneNodeDegeneration A g₁ g₀)

/-- (3.5): the difference of the theta terms converges to that of the normalizations. -/
theorem theta_difference_tendsto :
    Tendsto (fun t => D.theta₁ t - D.theta₀ t) D.F (𝓝 (D.theta₁' - D.theta₀')) := by
  have hll := loglog_difference_tendsto_zero D.ℓ D.x₁ D.x₀ (1 / (2 * Real.pi))
    (by positivity) D.ℓ_pos D.lemma36₁ D.lemma36₀
  have h := (D.thm24₁.sub D.thm24₀).add hll
  rw [sub_zero, zero_add] at h
  have h' := h.add_const (D.theta₁' - D.theta₀')
  rw [zero_add] at h'
  refine h'.congr' (Eventually.of_forall fun t => ?_)
  ring

/-- The one-node adjacent-difference identity. -/
theorem adjacent_difference (D : OneNodeDegeneration A g₁ g₀) :
    A g₁ - A g₀ = A (g₁ - 1) - A (g₀ - 1) := by
  haveI := D.neBot
  have hsum := (D.thm312.add (D.thm311.div_const 2)).add D.theta_difference_tendsto
  have hconst : Tendsto (fun _ : D.α => (A g₁ - A g₀) / 4) D.F
      (𝓝 ((D.logDetS₁' - D.logDetS₀') + (D.c₁' - D.c₀') / 2 + (D.theta₁' - D.theta₀'))) := by
    refine hsum.congr' ?_
    filter_upwards [D.thm12_family₁, D.thm12_family₀] with t h1 h0
    linarith
  have hlim := tendsto_nhds_unique tendsto_const_nhds hconst
  have h1 := D.thm12_normal₁
  have h0 := D.thm12_normal₀
  linarith

end OneNodeDegeneration

/-- Linearity from the second-difference recurrence (3.6). -/
theorem linear_of_second_difference (A : ℕ → ℝ)
    (h : ∀ g, 2 ≤ g → A g - A (g - 1) = A (g - 1) - A (g - 2)) :
    ∀ g, A g = A 0 + g * (A 1 - A 0) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rcases g with _ | _ | g
    · simp
    · simp
    · have hg := h (g + 2) (by omega)
      simp only [show g + 2 - 1 = g + 1 by omega, show g + 2 - 2 = g by omega] at hg
      have h1 := ih (g + 1) (by omega)
      have h0 := ih g (by omega)
      push_cast at h1 h0 ⊢
      linarith

/-- **Theorem 3.13.** If for every g ≥ 2 there is a pair of one-node
degenerations of genera (g, g-1) as above, and a(1) = 0 (Theorem 8.2), then
a(g) = (1-g) a(0) for all g. -/
theorem theorem_3_13 (A : ℕ → ℝ)
    (hdeg : ∀ g, 2 ≤ g → Nonempty (OneNodeDegeneration A g (g - 1)))
    (ha1 : A 1 = 0) :
    ∀ g, A g = (1 - g) * A 0 := by
  have hrec : ∀ g, 2 ≤ g → A g - A (g - 1) = A (g - 1) - A (g - 2) := by
    intro g hg
    obtain ⟨D⟩ := hdeg g hg
    have := D.adjacent_difference
    rwa [show g - 1 - 1 = g - 2 by omega] at this
  intro g
  rw [linear_of_second_difference A hrec g, ha1]
  ring

end ArithCoh.Jorgenson.GenusLaw
