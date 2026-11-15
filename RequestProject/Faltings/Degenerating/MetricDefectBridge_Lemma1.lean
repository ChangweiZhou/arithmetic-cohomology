import RequestProject.Faltings.Degenerating.MetricDefectBridge_Defs

/-!
# Metric-defect bridge — Lemma 1: consequences of Theorem 7 along a ray

From `FaltingsDegenerationData` (the paper's Theorem 7, a named analytic
input) we prove: the principal part is `-6 log|det Y|(t) + t·graphPart`
(homogeneity), it determines `δ` up to a bounded term, and the two worked
examples of §7 are instances whose graph parts are COMPUTED
(`4 s g₁ g₂/g` and `(4g−1)/(3g) s`), with `g_Γ(K,K)`, `c(Γ)` as on p.83
(separating node: `g_Γ(K,K) = -s(g₁-g₂)²/g²`, `c(Γ) = s g₁ g₂/g²`).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.Bridge

open scoped BigOperators
open ArithCoh.Faltings.Degenerating.Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The principal part is linear in `t` up to the period term. -/
theorem principal_eq (Γ : DualGraph V E) (hg : 0 < Γ.graph.genusTotal) (L : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) : principal Γ L t = -6 * L t + t * Γ.graphPart :=
  by rw [principal, DualGraph.graphPart, GenusGraph.rhs7_scale Γ.edgeParam_pos hg ht]

/-- Theorem 7 restated. -/
theorem theorem7_formula {Γ : DualGraph V E} (D : FaltingsDegenerationData Γ) :
    ∃ C, ∀ t, (∀ e, 2 ≤ t * Γ.edgeParam e) → |D.delta t - principal Γ D.logDetY t| ≤ C :=
  D.theorem7

/-- Two degeneration data with the same period term have `δ` differing by a
bounded amount. -/
theorem principal_part_unique {Γ : DualGraph V E} (D₁ D₂ : FaltingsDegenerationData Γ)
    (h : D₁.logDetY = D₂.logDetY) :
    ∃ C, ∀ t, (∀ e, 2 ≤ t * Γ.edgeParam e) → |D₁.delta t - D₂.delta t| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := D₁.theorem7
  obtain ⟨C₂, hC₂⟩ := D₂.theorem7
  refine ⟨C₁ + C₂, fun t ht => ?_⟩
  have e1 := hC₁ t ht
  have e2 := hC₂ t ht
  rw [h] at e1
  calc |D₁.delta t - D₂.delta t|
      = |(D₁.delta t - principal Γ D₂.logDetY t) - (D₂.delta t - principal Γ D₂.logDetY t)| := by
        ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- The separating-node graph part is nonnegative. -/
theorem separatingNodePrincipal_nonneg {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) :
    0 ≤ separatingNodePrincipal N := by
  unfold separatingNodePrincipal
  have := N.se_pos
  positivity

/-- §7, separating node: the dual graph `twoV g₁ g₂` with direction `s_e`. -/
def sepGraph {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) : DualGraph (Fin 2) Unit :=
  ⟨twoV g₁ g₂, fun _ => N.se, fun _ => N.se_pos⟩

/-- The computed separating-node quantities (p.83, with the corrected sign). -/
theorem sepGraph_values {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) :
    (sepGraph N).greenKK = -(N.se * ((g₁ : ℝ) - g₂) ^ 2 / g ^ 2) ∧
    (sepGraph N).graphConst = N.se * g₁ * g₂ / g ^ 2 ∧
    (sepGraph N).graphPart = separatingNodePrincipal N := by
  have hg : 0 < g₁ + g₂ := N.hg ▸ N.hgpos
  have hs : ∀ e : Unit, 0 < (fun _ => N.se) e := fun _ => N.se_pos
  have hcast : ((g₁ : ℝ) + g₂) = g := by exact_mod_cast N.hg
  have h := TwoV.separating hs hg
  refine ⟨?_, ?_, ?_⟩
  · rw [DualGraph.greenKK, ← hcast]; exact h.2.2.2.2.2.2.2.1
  · rw [DualGraph.graphConst, ← hcast]; exact h.2.2.2.2.2.2.1
  · rw [DualGraph.graphPart, separatingNodePrincipal, ← hcast]; exact h.2.2.2.2.2.2.2.2

/-- §7, separating node: a degeneration datum from the explicit asymptotic
`δ(t) = -6 log|det Y|(t) + t·4 s_e g₁ g₂/g + O(1)`. -/
def separatingNodeData_of {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂)
    (δfun logDetY : ℝ → ℝ)
    (hδ : ∃ C, ∀ t, 2 ≤ t * N.se →
      |δfun t - (-6 * logDetY t + t * separatingNodePrincipal N)| ≤ C) :
    FaltingsDegenerationData (sepGraph N) where
  delta := δfun
  logDetY := logDetY
  theorem7 := by
    obtain ⟨C, hC⟩ := hδ
    refine ⟨C, fun t ht => ?_⟩
    have ht0 : 0 < t := by
      have h2 : 2 ≤ t * N.se := ht (); have := N.se_pos; by_contra h; push_neg at h; nlinarith
    have hgt : 0 < (sepGraph N).graph.genusTotal := by
      show 0 < (twoV g₁ g₂).genusTotal; rw [TwoV.genusTotal, N.hg]; exact N.hgpos
    rw [principal_eq _ hgt _ ht0, (sepGraph_values N).2.2]
    exact hC t (ht ())

/-- §7, loop node: one vertex of genus `g - 1` with a loop, direction `s_e`. -/
def loopGraph {g : ℕ} (N : LoopNodeData g) : DualGraph Unit Unit :=
  ⟨loopG (g - 1), fun _ => N.se, fun _ => N.se_pos⟩

theorem loopGraph_graphPart {g : ℕ} (N : LoopNodeData g) :
    (loopGraph N).graphPart = (4 * g - 1) / (3 * g) * N.se := by
  have hs : ∀ e : Unit, 0 < (fun _ => N.se) e := fun _ => N.se_pos
  have h := (LoopG.nonseparating (g₀ := g - 1) hs).2.2.2.2.2
  have hg : g - 1 + 1 = g := by have := N.hg; omega
  rw [DualGraph.graphPart]; rw [hg] at h; exact h

/-- With `log|det Y|(t) = log(t s_e)` the principal part at `t = 1` is the
paper's `−6·log(s_e) + (4g−1)/(3g)·s_e`. -/
theorem loopGraph_principal_one {g : ℕ} (N : LoopNodeData g) :
    principal (loopGraph N) (fun t => Real.log (t * N.se)) 1 = loopNodePrincipal N := by
  have hgt : 0 < (loopGraph N).graph.genusTotal := by
    show 0 < (loopG (g - 1)).genusTotal; rw [LoopG.genusTotal]; omega
  rw [principal_eq _ hgt _ one_pos, loopGraph_graphPart, loopNodePrincipal]; ring_nf

/-- §7, loop node: a degeneration datum from the explicit asymptotic
`δ(t) = −6·log(t s_e) + t·(4g−1)/(3g)·s_e + O(1)`. -/
def loopNodeData_of {g : ℕ} (N : LoopNodeData g) (δfun : ℝ → ℝ)
    (hδ : ∃ C, ∀ t, 2 ≤ t * N.se →
      |δfun t - (-6 * Real.log (t * N.se) + t * ((4 * g - 1) / (3 * g) * N.se))| ≤ C) :
    FaltingsDegenerationData (loopGraph N) where
  delta := δfun
  logDetY := fun t => Real.log (t * N.se)
  theorem7 := by
    obtain ⟨C, hC⟩ := hδ
    refine ⟨C, fun t ht => ?_⟩
    have ht0 : 0 < t := by
      have h2 : 2 ≤ t * N.se := ht (); have := N.se_pos; by_contra h; push_neg at h; nlinarith
    have hgt : 0 < (loopGraph N).graph.genusTotal := by
      show 0 < (loopG (g - 1)).genusTotal; rw [LoopG.genusTotal]; omega
    rw [principal_eq _ hgt _ ht0, loopGraph_graphPart]
    exact hC t (ht ())

end ArithCoh.Faltings.Degenerating.Bridge
