import RequestProject.Faltings.Degenerating.Graph.ContinuityRHS
import RequestProject.Faltings.Degenerating.Graph.Examples

/-!
# Semistable degeneration setup (Faltings 2021, §3)

Basic setup of Faltings' "Arakelov geometry on degenerating curves"
(J. reine angew. Math. 771 (2021), 65–84): the dual graph `Γ = (V, E)` of
the special fibre, with genera `g_v`, and for each edge the local equation
`t_e` of the boundary divisor (`u_e v_e = t_e`); we store `logmod e = log|t_e| < 0`
and the paper's parameter `s_e = -log|t_e| > 0` (`sParam`).

The graph is an actual `Graph.GenusGraph` (finite, connected, loops and
multi-edges allowed).  The Arakelov edge weights `w_e`, the vertex measure
`μ′` and the canonical divisor `K` are no longer free data: they are
COMPUTED from the graph and the lengths `s` (`weight`, `muPrime`, `canonDiv`
below delegate to `RequestProject/Faltings/Degenerating/Graph/`).
Earlier versions stored `w_e` and `μ₀` as unconstrained reals.
-/

noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open ArithCoh.Faltings.Degenerating.Graph

/-- Degeneration parameters (§3): the dual graph and the log-moduli `log|t_e|`. -/
structure DegenerationInput (V E : Type*) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] where
  graph : GenusGraph V E
  /-- `logmod e = log |t_e|` for the local boundary equation at the `e`-node. -/
  logmod : E → ℝ
  hlog : ∀ e, logmod e < 0
  /-- The genus `g = Σ g_v + rank H₁(Γ)` is at least `2`. -/
  hg : 2 ≤ graph.genusTotal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The paper's degeneration parameter `s_e = -log |t_e| > 0` (§3). -/
def sParam (inp : DegenerationInput V E) (e : E) : ℝ := -inp.logmod e

/-- `s_e > 0` since `|t_e| < 1`. -/
theorem sParam_pos (inp : DegenerationInput V E) (e : E) : 0 < sParam inp e := by
  unfold sParam; linarith [inp.hlog e]

/-- Valence (half-edges; a loop counts twice). -/
def valence (inp : DegenerationInput V E) (v : V) : ℕ := inp.graph.val v

/-- `K(v) = 2g_v − 2 + val(v)`: degree of `ω_C` on `C_v` (§6). -/
def canonDiv (inp : DegenerationInput V E) (v : V) : ℝ := inp.graph.canon v

/-- The Arakelov edge weight `w_e(s)` (p.77), computed from the graph. -/
def weight (inp : DegenerationInput V E) (s : E → ℝ) (e : E) : ℝ := inp.graph.weight s e

/-- The vertex measure `μ′(s)` (p.77), computed from the graph. -/
def muPrime (inp : DegenerationInput V E) (s : E → ℝ) (v : V) : ℝ := inp.graph.muPrime s v

theorem weight_mem (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e) (e : E) :
    0 ≤ weight inp s e ∧ weight inp s e ≤ 1 :=
  ⟨GenusGraph.weight_nonneg hs e, GenusGraph.weight_le_one hs e⟩

theorem muPrime_prob (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e) :
    (∀ v, 0 ≤ muPrime inp s v) ∧ ∑ v, muPrime inp s v = 1 :=
  ⟨GenusGraph.muPrime_nonneg hs, GenusGraph.muPrime_sum hs (by linarith [inp.hg])⟩

end ArithCoh.Faltings.Degenerating
