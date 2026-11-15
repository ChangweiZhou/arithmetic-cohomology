import RequestProject.Faltings.Degenerating.GraphGreen

/-!
# Theorem 7: definitions (Faltings 2021, §6)

The Faltings invariant `δ(C_s)` and `log|det Y|` as functions of the
degeneration parameters, Theorem 7's right-hand side, the named asymptotic
hypothesis (`Theorem7Data`), and the named loglog-domination
(`LogLogDominated`).

The graph part of the right-hand side is now the CONSTRUCTED
`Graph.GenusGraph.rhs7` (proved: equal to p.82's second display, homogeneous
of degree 1, continuous on `s > 0`, and bounded below as in p.83).  Only the
analytic statements (`Theorem7Data`, `LogLogDominated`) remain hypotheses.
-/

noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open ArithCoh.Faltings.Degenerating.Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The Faltings invariant `δ(C_s)` and `log|det Y|` as functions of the
degeneration parameters. -/
structure FaltingsDeltaData (inp : DegenerationInput V E) where
  deltaOf : (E → ℝ) → ℝ
  logDetY : (E → ℝ) → ℝ

/-- Theorem 7's right-hand side (Faltings 2021, p.83):
`−6·log|det Y| + g_Γ(K,K) + 4(g−1)·c(Γ) + Σ_e s_e + (g−1)/(3g)·Σ_e w_e²·s_e`. -/
def thm7RHS (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) (s : E → ℝ) : ℝ :=
  -6 * d.logDetY s + inp.graph.rhs7 s

theorem thm7RHS_expand (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) (s : E → ℝ) :
    thm7RHS inp d s = -6 * d.logDetY s + gKK inp s +
      4 * ((inp.graph.genusTotal : ℝ) - 1) * cGamma inp s + ∑ e, s e +
      ((inp.graph.genusTotal : ℝ) - 1) / (3 * inp.graph.genusTotal) *
        ∑ e, weight inp s e ^ 2 * s e := by
  simp only [thm7RHS, GenusGraph.rhs7, gKK, cGamma, weight]; ring

/-- Theorem 7 (Faltings 2021): `δ(C_s)` is asymptotic to `thm7RHS`, i.e. the
difference is uniformly bounded for `min_e s_e ≥ 2`.  This is the paper's
analytic core (§§2–6: degenerating metrics and period matrices); it stays a
NAMED hypothesis.  The graph quantities in it are constructed, not assumed. -/
structure Theorem7Data (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) where
  bound : ∃ C, 0 ≤ C ∧ ∀ s : E → ℝ, (∀ e, 2 ≤ s e) → |d.deltaOf s - thm7RHS inp d s| ≤ C

/-- Named: the `log|det Y|` loglog singularity is dominated by the `s_e`
terms (paper p.83: "thus is dominated by the other terms"). -/
structure LogLogDominated (inp : DegenerationInput V E) (d : FaltingsDeltaData inp) where
  bound : ∃ C4, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
    -6 * d.logDetY s + (1 / 2) * ∑ e, s e ≥ -C4

end ArithCoh.Faltings.Degenerating
