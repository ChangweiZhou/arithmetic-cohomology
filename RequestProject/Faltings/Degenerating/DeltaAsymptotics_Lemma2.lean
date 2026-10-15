module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs
public import Mathlib.Algebra.BigOperators.Field

/-!
# From the midpoint expression to Theorem 7 (Faltings 2021, pp. 82–83)

The paper derives Theorem 7 via an intermediate "midpoint expression"
(p. 82): after replacing each annulus midpoint `M_e` by the endpoint
average `(A_e+B_e)/2` (so the divisor `D` becomes `K/2`),
`δ(C_s)` is asymptotic to
`-6·log|det Y| - g_Γ(K,K) - 4·Σ_v (g_v-1)·g_Γ(v,v) - 4·Σ_e g_Γ(M_e,M_e)`
`  + Σ_e (2-w_e)·s_e + ((g-1)/(3g))·Σ_e w_e²·s_e`.
With the paper's p. 83 identities
`g_Γ(M_e,M_e) = ½(g_Γ(A_e,A_e)+g_Γ(B_e,B_e)) - g_Γ(A_e-B_e,A_e-B_e)/4` and
`g_Γ(A_e-B_e,A_e-B_e) = -s_e·(1-w_e)`,
this equals Theorem 7's `thm7RHS`. The repackaging of the vertex terms is
the paper's Lemma 3 (named here); the rest is PROVED pure algebra.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- `g_Γ(A_e−B_e, A_e−B_e)`, via the paper's p. 83 identity: the square
    `s`-norm of the projection in `ℝ^E` to the perpendicular space of `X`. -/
noncomputable def greenDiffOf {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (s : E → ℝ) (e : E) : ℝ :=
  -(s e) * (1 - inp.weight e)

/-- `g_Γ(M_e, M_e)` via the paper's midpoint formula. -/
noncomputable def greenMidOf {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (s : E → ℝ) (e : E) : ℝ :=
  (gd.g s (inp.graph.src e) (inp.graph.src e)
    + gd.g s (inp.graph.tgt e) (inp.graph.tgt e)) / 2
    - greenDiffOf inp s e / 4

/-- The p. 82 midpoint expression (after `D` becomes `K/2`). -/
noncomputable def midpointRHS {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp) (s : E → ℝ) : ℝ :=
  -6 * d.logDetY s - gKK inp gd s
    - 4 * ∑ v, ((inp.graph.genus v : ℝ) - 1) * gd.g s v v
    - 4 * ∑ e, greenMidOf inp gd s e
    + ∑ e, (2 - inp.weight e) * s e
    + ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal)
      * ∑ e, (inp.weight e)^2 * s e

/-- Paper Lemma 3 (repackaging, used on p. 83): the vertex Green's-function
    terms combine as
    `-g_Γ(K,K) - 4·Σ_v (g_v-1)·g(v,v) - 2·Σ_e (g(A_e,A_e)+g(B_e,B_e))`
    ` = +g_Γ(K,K) + 4(g-1)·c(Γ)`.
    NAMED (metrized-graph theory; consistent with the sibling's `cGamma`). -/
def lemma3_repackaging {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) : Prop :=
  ∀ s : E → ℝ,
    -gKK inp gd s
      - 4 * ∑ v, ((inp.graph.genus v : ℝ) - 1) * gd.g s v v
      - 2 * ∑ e, (gd.g s (inp.graph.src e) (inp.graph.src e)
          + gd.g s (inp.graph.tgt e) (inp.graph.tgt e))
    = gKK inp gd s + 4 * ((inp.genusTotal : ℝ) - 1) * cGamma inp gd s

/-- PROVED: the midpoint expression equals Theorem 7's RHS. This is the
    paper's p. 83 computation, from the three p. 83 identities. -/
theorem midpoint_eq_thm7RHS {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (h3 : lemma3_repackaging inp gd) (s : E → ℝ) :
    midpointRHS inp gd d s = thm7RHS inp gd d s := by
  have hmid : ∑ e, greenMidOf inp gd s e
      = (∑ e, (gd.g s (inp.graph.src e) (inp.graph.src e)
          + gd.g s (inp.graph.tgt e) (inp.graph.tgt e))) / 2
        - (∑ e, (-(s e) * (1 - inp.weight e))) / 4 := by
    unfold greenMidOf greenDiffOf
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hdiff : ∑ e, (-(s e) * (1 - inp.weight e))
      = -(∑ e, s e) + ∑ e, inp.weight e * s e := by
    have h : ∀ e : E, (-(s e) * (1 - inp.weight e))
        = (-s e + inp.weight e * s e) := fun e => by ring
    rw [Finset.sum_congr rfl (fun e _ => h e), Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
  have hw2 : ∑ e, (2 - inp.weight e) * s e
      = 2 * (∑ e, s e) - ∑ e, inp.weight e * s e := by
    have h : ∀ e : E, ((2 - inp.weight e) * s e)
        = (2 * s e - inp.weight e * s e) := fun e => by ring
    rw [Finset.sum_congr rfl (fun e _ => h e), Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold midpointRHS thm7RHS
  rw [hmid, hdiff, hw2]
  have h3s := h3 s
  linear_combination h3s

end ArithCoh.Faltings.Degenerating
