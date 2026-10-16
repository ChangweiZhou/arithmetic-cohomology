module

public import RequestProject.Faltings.Degenerating.GraphGreen

/-!
# Theorem 7: definitions (Faltings 2021, §6)

The Faltings invariant `δ(C_s)` and `log|det Y|` as functions of the
degeneration parameters, Theorem 7's right-hand side, the named asymptotic
hypothesis (`Theorem7Data`), and the named loglog-domination
(`LogLogDominated`). See `DeltaAsymptotics_Sharp` / `DeltaAsymptotics_Printed`
for the proved consequences.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- The Faltings invariant `δ(C_s)` and `log|det Y|` as functions of the
degeneration parameters. -/
public structure FaltingsDeltaData {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) where
  deltaOf : (E → ℝ) → ℝ
  logDetY : (E → ℝ) → ℝ

/-- Theorem 7's right-hand side (Faltings 2021, p.83):
`−6·log|det Y| + g_Γ(K,K) + 4(g−1)·c(Γ) + Σ_e s_e + (g−1)/(3g)·Σ_e w_e²·s_e`. -/
public def thm7RHS {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (inp : DegenerationInput V E) (gd : GraphGreenData inp)
    (d : FaltingsDeltaData inp) (s : E → ℝ) : ℝ :=
  -6 * d.logDetY s + gKK inp gd s
    + 4 * ((inp.genusTotal : ℝ) - 1) * cGamma inp gd s
    + ∑ e, s e
    + ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal) * ∑ e, (inp.weight e)^2 * s e

/-- Theorem 7 (Faltings 2021): `δ(C_s)` is asymptotic to `thm7RHS`, i.e. the
difference is uniformly bounded for `min_e s_e ≥ 2`. The estimate itself is
the paper's analytic core; recorded as named data.

**Why this needs new analysis (not derivable from the 1984 formalization):**
The 1984 paper studies arithmetic surfaces over `Spec O_K` (intersection
theory, heights, Riemann–Roch). Theorem 7 concerns a *complex-analytic*
degenerating family over a punctured disc, with:
- Admissible metrics on the degenerating family (§§2–4): the Arakelov metric
  degenerates, and the analysis tracks the metric through the nodes.
- The graph Green's function (§5): solves `Δ(s)φ = μ₀ − δ_P` on the dual
  graph; the 1984 formalization has no graph Green's function.
- Period matrix asymptotics (§6): the `−6·log|det Y|` loglog singularity
  comes from the degenerating period matrix; the 1984 paper has no period
  matrices.
None of these objects exist in the 1984 formalization. The 1984 results
(Theorems 1–9) are about fixed arithmetic surfaces, not degenerating
families. Discharging `Theorem7Data` requires formalizing §§2–6 of the
2021 paper, which is independent analytic geometry. -/
public structure Theorem7Data {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp) where
  bound : ∃ C, 0 ≤ C ∧ ∀ s : E → ℝ, (∀ e, 2 ≤ s e) → |d.deltaOf s - thm7RHS inp gd d s| ≤ C

/-- Named: the `log|det Y|` loglog singularity is dominated by the `s_e`
terms (paper p.83: "thus is dominated by the other terms"). -/
public structure LogLogDominated {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp) where
  bound : ∃ C4, ∀ s : E → ℝ, (∀ e, 2 ≤ s e) →
    -6 * d.logDetY s + (1 / 2) * ∑ e, s e ≥ -C4

end ArithCoh.Faltings.Degenerating
