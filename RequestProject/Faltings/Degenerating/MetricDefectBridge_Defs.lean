module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Metric-defect bridge — definitions

Faltings, "Arakelov geometry on degenerating curves"
(J. reine angew. Math. 771 (2021), 65–84).

The paper studies the Faltings invariant `δ` (there written `ı`) under
semistable degeneration. Its main result (Theorem 7) gives the asymptotics
of `δ` in terms of the dual graph `Γ`: local discriminants and the graph
Green function.

This file defines the degeneration data and Theorem 7 as a NAMED analytic
input (`FaltingsDegenerationData`), plus the Arakelov-side boundary data
(`ArakelovBoundaryData`) the paper does not supply. No `sorry` — the
analysis is named, never faked.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.Bridge

/-- Dual graph of a semistable degeneration (Faltings §1, §7):
vertices are components (with genera), edges are nodes with parameters
`s_e = -log |t_e| > 0` (the paper's §5 parameter). Records the two graph quantities in Theorem 7: the
Green function `g_Γ(K,K)` and the graph constant `c(Γ)`. -/
public structure DualGraph where
  nV : ℕ
  genus : Fin nV → ℕ
  nE : ℕ
  edgeParam : Fin nE → ℝ
  edgeParam_pos : ∀ e, 0 < edgeParam e
  /-- The graph Green function `g_Γ(K,K)`. -/
  greenKK : ℝ
  /-- The graph constant `c(Γ)`. -/
  graphConst : ℝ

/-- Faltings §7, Theorem 7 as a named analytic input.

For a versal deformation of a punctured semistable curve, the Faltings
invariant `δ(s)` is asymptotic, uniformly in `s`, to an explicit formula
in the dual graph (the `principal` part: `−6·log|det Y|` plus the graph
terms in `g_Γ`, `c(Γ)`, the `s_e`), up to a uniformly bounded remainder.
The paper's conclusion: `δ` is bounded below. -/
public structure FaltingsDegenerationData (Γ : DualGraph) (g : ℕ) where
  /-- The Faltings invariant `δ(s)` on the degenerating family. -/
  delta : ℝ → ℝ
  /-- Theorem 7's explicit principal part (graph formula). -/
  principal : ℝ → ℝ
  /-- The uniformly bounded remainder. -/
  boundedRem : ℝ → ℝ
  remainder_bounded : ∃ C, ∀ s, |boundedRem s| ≤ C
  /-- Theorem 7: `δ(s) = principal(s) + bounded`. -/
  theorem7 : ∀ s, delta s = principal s + boundedRem s
  /-- The paper's conclusion: `δ` is bounded below. -/
  bounded_below : ∃ m, ∀ s, m ≤ delta s

/-- The Arakelov metric's boundary behavior under the same degeneration.
NAMED analytic input: the paper studies `δ` (the Faltings side), not the
Arakelov Green metric. Its degeneration is a separate analytic datum. -/
public structure ArakelovBoundaryData where
  /-- Arakelov log-norm as a function of the degeneration parameter. -/
  hAr : ℝ → ℝ
  /-- Its principal part at the boundary. -/
  principalAr : ℝ → ℝ
  /-- Uniformly bounded remainder. -/
  boundedRemAr : ℝ → ℝ
  remainder_bounded : ∃ C, ∀ s, |boundedRemAr s| ≤ C
  /-- Boundary decomposition. -/
  boundary : ∀ s, hAr s = principalAr s + boundedRemAr s

/-- Faltings §7, first worked example: a separating node. One edge `e`
joins two vertices of genera `g₁, g₂` (`g₁ + g₂ = g`); the asymptotic of
`δ` is `4·s_e·g₁·g₂/g` (cf. Jorgenson [6, Thm 3.4], Wentworth [7]). -/
public structure SeparatingNodeData (g g₁ g₂ : ℕ) where
  hg : g₁ + g₂ = g
  hgpos : 0 < g
  /-- The node parameter `s_e > 0`. -/
  se : ℝ
  se_pos : 0 < se

/-- The explicit principal part for a separating node. -/
public def separatingNodePrincipal {g g₁ g₂ : ℕ} (N : SeparatingNodeData g g₁ g₂) : ℝ :=
  4 * N.se * g₁ * g₂ / g

/-- Faltings §7, second worked example: an irreducible nodal degeneration.
The dual graph has one vertex and one loop edge; `log|det Y|` is asymptotic
to `log(s_e)`, and `δ` has asymptotic `−6·log(s_e) + (4g−1)/(3g)·s_e`
(cf. [6, Thm 4.8], [7, Main Theorem]). -/
public structure LoopNodeData (g : ℕ) where
  hg : 1 < g
  /-- The node parameter `s_e > 0`. -/
  se : ℝ
  se_pos : 0 < se

/-- The explicit principal part for a loop node. -/
public def loopNodePrincipal {g : ℕ} (N : LoopNodeData g) : ℝ :=
  -6 * Real.log N.se + (4 * g - 1) / (3 * g) * N.se

end ArithCoh.Faltings.Degenerating.Bridge
