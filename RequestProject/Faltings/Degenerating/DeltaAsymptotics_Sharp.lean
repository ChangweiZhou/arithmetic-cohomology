module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs

/-!
# Theorem 7: sharp lower bound (Faltings 2021, p.83)

Substituting Lemma 6's estimate into Theorem 7. PROVED by pure algebra.

NOTE (coefficient flag): direct substitution gives the `c(Γ)`-coefficient
`4(g−1)(3g−2)/(2g−1)`; the paper prints `4g(g−1)/(2g−1)`. The printed form
is weaker but valid (see `DeltaAsymptotics_Printed`).
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- Pure algebra: substituting Lemma 6's estimate into Theorem 7's RHS.
The combined `c(Γ)`-coefficient is `4(g−1) + (2g−2)²/(2g−1)`
`= 4(g−1)(3g−2)/(2g−1)`. -/
public theorem rhs_lower_bound_step (g : ℕ) (hg : 2 ≤ g)
    (L GKK cΓ S1 S2 : ℝ)
    (hest : GKK ≥ cΓ * (2 * (g : ℝ) - 2)^2 / (2 * (g : ℝ) - 1)) :
    -6 * L + GKK + 4 * ((g : ℝ) - 1) * cΓ + S1 + ((g : ℝ) - 1) / (3 * g) * S2
      ≥ -6 * L + 4 * ((g : ℝ) - 1) * (3 * (g : ℝ) - 2) / (2 * (g : ℝ) - 1) * cΓ
        + S1 + ((g : ℝ) - 1) / (3 * g) * S2 := by
  have hne : (2 : ℝ) * (g : ℝ) - 1 ≠ 0 := by
    have h2g : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hcoeff : 4 * ((g:ℝ) - 1) * (3*(g:ℝ)-2) / (2*(g:ℝ)-1)
      = 4 * ((g:ℝ) - 1) + (2*(g:ℝ)-2)^2 / (2*(g:ℝ)-1) := by
    rw [div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]
    ring
  have h1 : (4 * ((g:ℝ)-1) * (3*(g:ℝ)-2) / (2*(g:ℝ)-1)) * cΓ
      = 4 * ((g:ℝ)-1) * cΓ + cΓ * (2*(g:ℝ)-2)^2 / (2*(g:ℝ)-1) := by
    rw [hcoeff]
    ring
  have key : GKK + 4 * ((g:ℝ)-1) * cΓ
      ≥ (4 * ((g:ℝ)-1) * (3*(g:ℝ)-2) / (2*(g:ℝ)-1)) * cΓ := by
    rw [h1]
    linarith [hest]
  linarith [key]

/-- Sharp lower bound from Theorem 7 + Lemma 6 (paper p.83, corrected
coefficient). PROVED. -/
public theorem sharp_lower_bound {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (l6 : Lemma6Data inp gd) (t7 : Theorem7Data inp gd d)
    (s : E → ℝ) (hs : ∀ e, 2 ≤ s e) :
    ∃ C, 0 ≤ C ∧ d.deltaOf s
      ≥ -6 * d.logDetY s
        + 4 * ((inp.genusTotal : ℝ) - 1) * (3 * inp.genusTotal - 2)
          / (2 * inp.genusTotal - 1) * cGamma inp gd s
        + ((inp.genusTotal : ℝ) - 1) / (3 * inp.genusTotal)
          * ∑ e, (inp.weight e)^2 * s e
        + ∑ e, s e - C := by
  obtain ⟨C, hC0, hC⟩ := t7.bound
  refine ⟨C, hC0, ?_⟩
  have habs := hC s hs
  rw [abs_le] at habs
  obtain ⟨hlo, _⟩ := habs
  have hstep := rhs_lower_bound_step inp.genusTotal inp.hg (d.logDetY s)
    (gKK inp gd s) (cGamma inp gd s) (∑ e, s e)
    (∑ e, (inp.weight e)^2 * s e) (l6.est s)
  unfold thm7RHS at hlo
  linarith [hlo, hstep]

end ArithCoh.Faltings.Degenerating
