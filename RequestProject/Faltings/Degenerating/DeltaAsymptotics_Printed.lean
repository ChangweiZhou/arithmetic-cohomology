module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Sharp

/-!
# Theorem 7: printed bound and "δ bounded below" (Faltings 2021, p.83)

* `printed_lower_bound`: the paper's printed (weaker) coefficient
  `4g(g−1)/(2g−1)` as a corollary of the sharp bound — valid since
  `3g−2 ≥ g` and `c(Γ) ≥ 0`. PROVED.
* `delta_bounded_below`: the paper's "hence the δ-function is bounded
  below", from the sharp bound plus the named loglog domination. PROVED.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- The paper's printed coefficient is weaker but valid: for `g ≥ 1`,
`4(g−1)(3g−2)/(2g−1) ≥ 4g(g−1)/(2g−1)`. PROVED. -/
public theorem coeff_ge (g : ℕ) (hg : 1 ≤ g) :
    4 * ((g : ℝ) - 1) * (3 * (g : ℝ) - 2) / (2 * (g : ℝ) - 1)
      ≥ 4 * (g : ℝ) * ((g : ℝ) - 1) / (2 * (g : ℝ) - 1) := by
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hpos : (0 : ℝ) < 2 * (g : ℝ) - 1 := by linarith
  have h1 : 4 * ((g : ℝ) - 1) * (3 * (g : ℝ) - 2) ≥ 4 * (g : ℝ) * ((g : ℝ) - 1) := by
    nlinarith
  exact (div_le_div_iff_of_pos_right hpos).mpr h1

/-- The paper's printed lower bound (p.83). PROVED as a corollary. -/
public theorem printed_lower_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (l6 : Lemma6Data inp gd) (t7 : Theorem7Data inp gd d)
    (s : E → ℝ) (hs : ∀ e, 2 ≤ s e) :
    ∃ C, 0 ≤ C ∧ d.deltaOf s
      ≥ -6 * d.logDetY s
        + 4 * (inp.genusTotal : ℝ) * ((inp.genusTotal : ℝ) - 1)
          / (2 * inp.genusTotal - 1) * cGamma inp gd s
        + ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal)
          * ∑ e, (inp.weight e)^2 * s e
        + ∑ e, s e - C := by
  obtain ⟨C, hC0, hsharp⟩ := sharp_lower_bound inp gd d l6 t7 s hs
  refine ⟨C, hC0, ?_⟩
  have hc := cGamma_nonneg inp gd s
  have hginp := inp.hg
  have hcg := coeff_ge inp.genusTotal (by omega)
  have hmul := mul_le_mul_of_nonneg_right hcg hc
  linarith [hsharp, hmul]

/-- The paper's conclusion: "Hence the δ-function is bounded below."
PROVED from the sharp bound + the named loglog domination. -/
public theorem delta_bounded_below {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (l6 : Lemma6Data inp gd) (t7 : Theorem7Data inp gd d)
    (lld : LogLogDominated inp d) (s : E → ℝ) (hs : ∀ e, 2 ≤ s e) :
    ∃ C5, d.deltaOf s ≥ -C5 := by
  obtain ⟨C, hC0, hsharp⟩ := sharp_lower_bound inp gd d l6 t7 s hs
  obtain ⟨C4, h4⟩ := lld.bound
  have h4s := h4 s hs
  have hc := cGamma_nonneg inp gd s
  have hS1 : (0 : ℝ) ≤ ∑ e, s e :=
    Finset.sum_nonneg (fun e _ => le_trans (by norm_num) (hs e))
  have hS2 : (0 : ℝ) ≤ ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal)
      * ∑ e, (inp.weight e)^2 * s e := by
    apply mul_nonneg
    · apply div_nonneg _ (by positivity)
      have hg2 : (2 : ℝ) ≤ (inp.genusTotal : ℝ) := by exact_mod_cast inp.hg
      linarith
    · apply Finset.sum_nonneg
      intro e _
      have hse : (0 : ℝ) ≤ s e := le_trans (by norm_num) (hs e)
      positivity
  have hg2 : (2 : ℝ) ≤ (inp.genusTotal : ℝ) := by exact_mod_cast inp.hg
  have hcoeff_nn : (0 : ℝ) ≤ 4 * ((inp.genusTotal : ℝ) - 1)
      * (3 * inp.genusTotal - 2) / (2 * inp.genusTotal - 1) := by
    have h1 : (0 : ℝ) < (inp.genusTotal : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < 3 * (inp.genusTotal : ℝ) - 2 := by linarith
    have h3 := mul_pos h1 h2
    have hden : (0 : ℝ) < 2 * (inp.genusTotal : ℝ) - 1 := by linarith
    have h4 : (0 : ℝ) < 4 * ((inp.genusTotal : ℝ) - 1) * (3 * inp.genusTotal - 2) := by
      linarith
    exact le_of_lt (div_pos h4 hden)
  refine ⟨C4 + C, ?_⟩
  have hcc := mul_nonneg hcoeff_nn hc
  linarith [hsharp, h4s, hcc, hS1, hS2]

end ArithCoh.Faltings.Degenerating
