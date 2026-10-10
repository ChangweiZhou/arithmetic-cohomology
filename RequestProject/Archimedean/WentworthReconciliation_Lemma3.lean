module

public import RequestProject.Archimedean.WentworthConstants

/-!
# Reconciliation lemma 3: sign-convention ledger and shift propagation

The three `a(0)` sign/normalization conventions in the literature (addendum,
Jorgenson, Wentworth 2008 raw) as one inductive type with proved pairwise
conversions (importing worker 1's theorems), the `(1−g)`-propagation of the
`4·log(2π)` raw-formula shift, and Proposition 3.3 in Remark 3.4 form.

Part of the divide-and-rule split of `WentworthReconciliation`.
-/

public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- The three sign/normalization conventions for Deligne's `a(0)` in the
literature. -/
inductive A0Convention where
  | Addendum : A0Convention
  | Jorgenson : A0Convention
  | Bose2008 : A0Convention
  deriving DecidableEq

/-- The `a(0)` value in each convention, as a function of `ζ'(−1)`.
Uses the canonical definitions from `WentworthConstants` (never redefined). -/
def a0Of : A0Convention → (ℝ → ℝ)
  | .Addendum => deligneA0
  | .Jorgenson => jorgensonA0
  | .Bose2008 => boseA0

/-- Jorgenson's convention is the negation of the addendum's (the addendum:
"we again note the difference in sign"). -/
theorem conv_jorgenson_addendum (ζd : ℝ) :
    a0Of .Jorgenson ζd = -(a0Of .Addendum ζd) :=
  jorgenson_neg_deligne ζd

/-- Wentworth 2008's raw `a₀` differs from Jorgenson's by `4·log(2π)`
(the route-analysis qualification: do not cite Remark 1.5 alone). -/
theorem conv_bose_jorgenson (ζd : ℝ) :
    a0Of .Bose2008 ζd = a0Of .Jorgenson ζd + 4 * Real.log (2 * Real.pi) :=
  bose_a0_vs_jorgenson ζd

/-- Composite conversion: 2008 raw vs the addendum. -/
theorem conv_bose_addendum (ζd : ℝ) :
    a0Of .Bose2008 ζd = -(a0Of .Addendum ζd) + 4 * Real.log (2 * Real.pi) := by
  have h1 := conv_jorgenson_addendum ζd
  have h2 := conv_bose_jorgenson ζd
  linarith

/-- `a(g) = (1−g)·a(0)` in each convention. -/
def agOf (c : A0Convention) (ζd : ℝ) (g : ℕ) : ℝ :=
  (1 - (g : ℝ)) * a0Of c ζd

/-- The addendum convention recovers the canonical `deligneAg`. -/
theorem agOf_addendum (ζd : ℝ) (g : ℕ) :
    agOf .Addendum ζd g = deligneAg ζd g := by
  simp only [agOf, a0Of, deligneAg]

/-- The sign flip propagates to every genus. -/
theorem conv_ag_jorgenson_addendum (ζd : ℝ) (g : ℕ) :
    agOf .Jorgenson ζd g = -(agOf .Addendum ζd g) := by
  unfold agOf
  rw [conv_jorgenson_addendum]
  ring

/-- The `4·log(2π)` raw-formula shift propagates with the factor `(1−g)`:
at genus `g` the 2008/Jorgenson difference is `4(1−g)·log(2π)`. -/
theorem shift_propagation (ζd : ℝ) (g : ℕ) :
    agOf .Bose2008 ζd g
      = agOf .Jorgenson ζd g + 4 * (1 - (g : ℝ)) * Real.log (2 * Real.pi) := by
  unfold agOf
  rw [conv_bose_jorgenson]
  ring

/-- Addendum Remark 3.4: `a(g) = −c_g − 4(g+1)·log(2π)`
(the `π`-free form; see the correction note in `WentworthConstants`). -/
theorem prop33_remark34 (ζd : ℝ) (g : ℕ) :
    deligneAg ζd g
      = -wCg ζd g - 4 * ((g : ℝ) + 1) * Real.log (2 * Real.pi) := by
  have h := prop33_corrected ζd g
  linarith

end ArithCoh.Archimedean.Wentworth
