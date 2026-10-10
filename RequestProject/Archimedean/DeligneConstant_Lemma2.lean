module

public import RequestProject.Archimedean.DeligneConstant_Lemma1

/-!
# Deligne constant — Lemma 2: the `(1−g)` factorization (Theorem 3.13)

The formalizable heart of Theorem 3.13's proof: vanishing second differences
plus `a(1) = 0` force `a(g) = (1−g)·a(0)`, applied to the degeneration input.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstant

variable (ζd : ℝ)

/-- The formalizable heart of Theorem 3.13's proof: vanishing second
differences plus `a(1) = 0` force `a(g) = (1−g)·a(0)`. -/
public theorem deligne_linear_of_diff {f : ℕ → ℝ}
    (hdiff : ∀ g : ℕ, 2 ≤ g → f g - f (g - 1) = f (g - 1) - f (g - 2))
    (h1 : f 1 = 0) (g : ℕ) : f g = (1 - (g : ℝ)) * f 0 := by
  have hstep : ∀ k : ℕ, f (k + 2) - f (k + 1) = f (k + 1) - f k := by
    intro k
    have h := hdiff (k + 2) (by omega)
    rwa [show k + 2 - 1 = k + 1 from by omega,
      show k + 2 - 2 = k from by omega] at h
  have hconst : ∀ k : ℕ, f (k + 1) - f k = f 1 - f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k
      have heq : k + 1 + 1 = k + 2 := by ring
      rw [heq]
      linarith [h, ih]
  have hsum : ∀ g : ℕ, f g = f 0 + (g : ℝ) * (f 1 - f 0) := by
    intro g
    induction g with
    | zero => simp
    | succ g ih =>
      have hc := hconst g
      have hfg : f (g + 1) = f g + (f 1 - f 0) := by linarith [hc]
      rw [hfg, ih]
      push_cast
      ring
  rw [hsum g, h1]
  ring

/-- The degeneration input for Theorem 3.13: the difference relation from
the relative hyperbolic spectral theory ([JoLu1], [JoLu2], [Lu]; Theorems
3.11, 3.12 and (3.5)), `a(1) = 0` (Theorem 8.2), and the P¹ evaluation of
`a(0)` (Definition 1.3 / Theorem 6.3). -/
public structure DegenerationInput (a : ℕ → ℝ) where
  /-- `a(g1) − a(g0) = a(g1−n) − a(g0−n)` for `n ≤ min(g0,g1)`. -/
  diff_rel : ∀ g1 g0 n : ℕ, n ≤ g0 → n ≤ g1 →
    a g1 - a g0 = a (g1 - n) - a (g0 - n)
  /-- Theorem 8.2: `a(1) = 0` (elliptic computation). -/
  a1_eq_zero : a 1 = 0
  /-- Definition 1.3 / Theorem 6.3: the P¹ constant is the paper's `a(0)`. -/
  a0_eval : a 0 = wentworthJorgensonA0 ζd

/-- Theorem 3.13 (Deligne's conjecture): the degeneration input forces
`a(g) = (1−g)·a(0)` with the paper's explicitly evaluated `a(0)`. -/
public theorem deligne_factorization {a : ℕ → ℝ} (D : DegenerationInput ζd a)
    (g : ℕ) : a g = jorgensonAg ζd g := by
  have hdiff : ∀ g' : ℕ, 2 ≤ g' →
      a g' - a (g' - 1) = a (g' - 1) - a (g' - 2) := by
    intro g' hg'
    have h := D.diff_rel g' (g' - 1) 1 (by omega) (by omega)
    rwa [show g' - 1 - 1 = g' - 2 from by omega] at h
  have hlin := deligne_linear_of_diff hdiff D.a1_eq_zero g
  rw [D.a0_eval] at hlin
  unfold jorgensonAg
  exact hlin

/-- Sign reconciliation: the paper's `a(g)` (Jorgenson convention) is the
negation of the addendum's `wentworthDeligneAg`. The repo's frozen
normalization is untouched. -/
public theorem jorgensonAg_neg_wentworthDeligneAg (g : ℕ) :
    jorgensonAg ζd g = -wentworthDeligneAg ζd g := by
  rw [wentworthDeligneAg_eq ζd g]
  unfold jorgensonAg
  rw [wentworthJorgensonNegDeligne ζd]
  ring

end ArithCoh.Archimedean.DeligneConstant
