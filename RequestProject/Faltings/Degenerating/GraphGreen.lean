import RequestProject.Faltings.Degenerating.Setup

/-!
# Graph Green's function (Faltings 2021, §5–§6)

`g_Γ` solving `Δ(s)φ = μ′ − δ_P`, `Σ φ μ′ = 0`, the invariant
`c(Γ) = −Σ_v μ′(v)·g_Γ(v,v) ≥ 0`, `g_Γ(K,A)`, `g_Γ(K,K)`, and Lemma 6.

Everything here is CONSTRUCTED and PROVED in
`RequestProject/Faltings/Degenerating/Graph/` for the actual graph of the
`DegenerationInput`.  An earlier version took the Green function as named data
(`GraphGreenData`) and recorded Lemma 6 with both signs flipped
(`Lemma6Data`); both are gone.
-/

noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators
open ArithCoh.Faltings.Degenerating.Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The graph Green function `g_Γ(s)`. -/
def gGamma (inp : DegenerationInput V E) (s : E → ℝ) : V → V → ℝ := inp.graph.gG s

/-- `c(Γ) = −Σ_v μ′(v)·g_Γ(v,v)` (Lemma 6). -/
def cGamma (inp : DegenerationInput V E) (s : E → ℝ) : ℝ := inp.graph.cGam s

/-- `g_Γ(K, A)`. -/
def gK (inp : DegenerationInput V E) (s : E → ℝ) (A : V) : ℝ := inp.graph.gKA s A

/-- `g_Γ(K, K)`. -/
def gKK (inp : DegenerationInput V E) (s : E → ℝ) : ℝ := inp.graph.gKK s

theorem genus_pos (inp : DegenerationInput V E) : 0 < inp.graph.genusTotal := by
  linarith [inp.hg]

/-- `c(Γ) ≥ 0`. PROVED. -/
theorem cGamma_nonneg (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e) :
    0 ≤ cGamma inp s :=
  GenusGraph.cGam_nonneg hs (genus_pos inp)

/-- `c(Γ)` is homogeneous of degree 1 in `s`. PROVED. -/
theorem cGamma_homog (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e)
    (c : ℝ) (hc : 0 < c) : cGamma inp (fun e => c * s e) = c * cGamma inp s :=
  GenusGraph.cGam_scale hs (genus_pos inp) hc

/-- `g_Γ(K,K)` is homogeneous of degree 1 in `s`. PROVED. -/
theorem gKK_homog (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e)
    (c : ℝ) (hc : 0 < c) : gKK inp (fun e => c * s e) = c * gKK inp s :=
  GenusGraph.gKK_scale hs (genus_pos inp) hc

/-- Lemma 6, identity: `g_Γ(K, A) = −g_Γ(A, A) − c(Γ)`. PROVED. -/
theorem lemma6_rel (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e) (A : V) :
    gK inp s A = -gGamma inp s A A - cGamma inp s :=
  GenusGraph.lemma6_rel hs (genus_pos inp) A

/-- Lemma 6, estimate, for `K ≥ 0` (semistable): `g_Γ(K,K) ≥ −c(Γ)(2g−2)²/(2g−1)`.
PROVED; false without `K ≥ 0` (`lemma6_ineq_fails_genus0_leaf`). -/
theorem lemma6_ineq (inp : DegenerationInput V E) {s : E → ℝ} (hs : ∀ e, 0 < s e)
    (hK : ∀ v, 0 ≤ canonDiv inp v) :
    -(cGamma inp s * (2 * inp.graph.genusTotal - 2) ^ 2 / (2 * inp.graph.genusTotal - 1)) ≤
      gKK inp s :=
  GenusGraph.lemma6_ineq hs (genus_pos inp) hK

end ArithCoh.Faltings.Degenerating
