module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-!
# Semistable degeneration setup (Faltings 2021, §3)

Formalizes the basic setup of Faltings' "Arakelov geometry on degenerating
curves" (J. reine angew. Math. 771 (2021), 65–84):

* a semistable family `C → S` with smooth generic fiber, degenerating over a
  divisor `D` (the discriminant);
* the dual graph `Γ = (V, E)` of the special fiber: vertices `v` ↔ components
  `C_v` (with genera `g_v`), edges `e` ↔ double points, with orientations;
* for each edge, the local equation `t_e` of the boundary divisor
  (`u_e v_e = t_e` at the node); we store `logmod e = log |t_e| < 0` and the
  paper's parameter `s_e = -log |t_e| > 0` (`sParam`);
* the Arakelov edge weights `w_e ∈ [0,1]` (§5), the limiting vertex measure
  `μ₀`, and the graph canonical divisor `K(v) = 2g_v − 2 + val(v)` (§6).

The deep analytic geometry (semistable models of Jacobians, theta
characteristics, §2–§4) is not formalized here; the graph Green's function
and the delta asymptotics live in the companion modules as named data.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- Dual graph `Γ = (V, E)` of the special fiber (§3): vertices ↔ components
`C_v` with genera `g_v`; edges ↔ nodes, with chosen orientations. -/
public structure DualGraph (V E : Type*) [Fintype V] [Fintype E] where
  src : E → V
  tgt : E → V
  genus : V → ℕ

/-- Degeneration parameters (§3, §5): the log-moduli `log |t_e|`, the Arakelov
edge weights, the limiting vertex measure, and the total genus. -/
public structure DegenerationInput (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  graph : DualGraph V E
  /-- `logmod e = log |t_e|` for the local boundary equation at the `e`-node. -/
  logmod : E → ℝ
  hlog : ∀ e, logmod e < 0
  /-- `w_e`: fraction of Arakelov measure carried by the `e`-annulus (§5). -/
  weight : E → ℝ
  hw0 : ∀ e, 0 ≤ weight e
  hw1 : ∀ e, weight e ≤ 1
  /-- `μ₀`: limiting vertex measure (§5). -/
  mu0 : V → ℝ
  hmu0 : ∀ v, 0 ≤ mu0 v
  hmu1 : ∑ v, mu0 v = 1
  /-- Total genus `g` of the smooth fibers. -/
  genusTotal : ℕ
  hg : 2 ≤ genusTotal

/-- The paper's degeneration parameter `s_e = -log |t_e| > 0` (§3). -/
public def sParam {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (e : E) : ℝ :=
  -inp.logmod e

/-- `s_e > 0` since `|t_e| < 1`. -/
public theorem sParam_pos {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    0 < sParam inp e := by
  unfold sParam
  linarith [inp.hlog e]

/-- Valence of a vertex: number of incident half-edges. -/
public def valence {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (v : V) : ℕ :=
  (Finset.univ.filter (fun e => inp.graph.src e = v)).card +
    (Finset.univ.filter (fun e => inp.graph.tgt e = v)).card

/-- `K(v) = 2g_v − 2 + val(v)`: degree of `ω_C` on the component `C_v` (§6). -/
public def canonDiv {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (v : V) : ℝ :=
  2 * (inp.graph.genus v : ℝ) - 2 + (valence inp v : ℝ)

end ArithCoh.Faltings.Degenerating
