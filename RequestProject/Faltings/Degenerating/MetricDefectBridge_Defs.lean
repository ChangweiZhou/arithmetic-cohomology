import RequestProject.Faltings.Degenerating.Graph.ContinuityRHS
import RequestProject.Faltings.Degenerating.Graph.Examples

/-!
# Metric-defect bridge — definitions

Faltings, "Arakelov geometry on degenerating curves"
(J. reine angew. Math. 771 (2021), 65–84).

The paper's Theorem 7 gives the asymptotics of the Faltings invariant `δ`
under semistable degeneration in terms of the dual graph `Γ`.  Here a
one-parameter degeneration approaches the boundary along a ray
`s = t·σ` (`s_e = -log|t_e|`, `σ_e > 0` fixed, `t → ∞`).

`FaltingsDegenerationData` records `δ(t)` and `log|det Y|(t)` together with
the Theorem 7 bound as a NAMED analytic input.  Its principal part is NOT a
free field (it used to be, which made the structure nearly vacuous): it is
`principal Γ logDetY t = -6 log|det Y|(t) + rhs7(Γ, tσ)` with `rhs7` the
CONSTRUCTED graph part (`Graph.GenusGraph.rhs7`), and `g_Γ(K,K)`, `c(Γ)` are
computed from the graph rather than stored.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.Bridge

open scoped BigOperators
open ArithCoh.Faltings.Degenerating.Graph

/-- Dual graph of a semistable degeneration with a direction of approach:
`s_e = t·σ_e`, where `s_e = -log|t_e| > 0` is the paper's §5 parameter. -/
structure DualGraph (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] where
  graph : GenusGraph V E
  /-- The direction `σ_e > 0`. -/
  edgeParam : E → ℝ
  edgeParam_pos : ∀ e, 0 < edgeParam e

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `g_Γ(K,K)` at `s = σ` (computed). -/
def DualGraph.greenKK (Γ : DualGraph V E) : ℝ := Γ.graph.gKK Γ.edgeParam

/-- `c(Γ)` at `s = σ` (computed). -/
def DualGraph.graphConst (Γ : DualGraph V E) : ℝ := Γ.graph.cGam Γ.edgeParam

/-- The graph part of Theorem 7 at `s = σ` (computed). -/
def DualGraph.graphPart (Γ : DualGraph V E) : ℝ := Γ.graph.rhs7 Γ.edgeParam

/-- Theorem 7's principal part along the ray `s = t·σ`. -/
def principal (Γ : DualGraph V E) (logDetY : ℝ → ℝ) (t : ℝ) : ℝ :=
  -6 * logDetY t + Γ.graph.rhs7 (fun e => t * Γ.edgeParam e)

/-- Faltings §7, Theorem 7 along a ray, as a named analytic input: `δ(t)` is
its (computed) principal part up to a bounded error once `min_e s_e ≥ 2`. -/
structure FaltingsDegenerationData (Γ : DualGraph V E) where
  /-- The Faltings invariant along the ray. -/
  delta : ℝ → ℝ
  /-- `log|det Y|` along the ray (period matrix; analytic input). -/
  logDetY : ℝ → ℝ
  /-- Theorem 7. -/
  theorem7 : ∃ C, ∀ t, (∀ e, 2 ≤ t * Γ.edgeParam e) → |delta t - principal Γ logDetY t| ≤ C

/-- The Arakelov metric's boundary behavior under the same degeneration.
NAMED analytic input: the paper studies `δ` (the Faltings side), not the
Arakelov Green metric. -/
structure ArakelovBoundaryData where
  hAr : ℝ → ℝ
  principalAr : ℝ → ℝ
  boundedRemAr : ℝ → ℝ
  remainder_bounded : ∃ C, ∀ s, |boundedRemAr s| ≤ C
  boundary : ∀ s, hAr s = principalAr s + boundedRemAr s

/-- Faltings §7, first worked example: a separating node. One edge `e`
joins two vertices of genera `g₁, g₂` (`g₁ + g₂ = g`). -/
structure SeparatingNodeData (g g₁ g₂ : ℕ) where
  hg : g₁ + g₂ = g
  hgpos : 0 < g
  /-- The node parameter `s_e > 0` (the direction `σ`). -/
  se : ℝ
  se_pos : 0 < se

/-- The explicit graph part for a separating node, `4·s_e·g₁·g₂/g`. -/
def separatingNodePrincipal {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) : ℝ :=
  4 * N.se * g₁ * g₂ / g

/-- Faltings §7, second worked example: an irreducible nodal degeneration
(one vertex of genus `g - 1`, one loop). -/
structure LoopNodeData (g : ℕ) where
  hg : 1 < g
  se : ℝ
  se_pos : 0 < se

/-- The explicit principal part for a loop node, `−6·log(s_e) + (4g−1)/(3g)·s_e`
(with the paper's `log|det Y| ≈ log s_e`). -/
def loopNodePrincipal {g : ℕ} (N : LoopNodeData g) : ℝ :=
  -6 * Real.log N.se + (4 * g - 1) / (3 * g) * N.se

end ArithCoh.Faltings.Degenerating.Bridge
