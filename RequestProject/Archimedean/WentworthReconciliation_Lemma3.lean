module

public import RequestProject.Archimedean.WentworthConstants

/-!
# Reconciliation lemma 3: sign-convention ledger and shift propagation

The addendum/Jorgenson sign presentations are the production convention
ledger. The retracted historical 2008 comparison is NOT a metric convention:
its raw expression is retained only as a real-valued formula outside the
convention type. Its algebraic shift does not establish an isometry or a
conversion of actual metrics. Wentworth's addendum introduction states that
the constants agree after normalization.

Part of the divide-and-rule split of `WentworthReconciliation`.
-/

public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- Production sign presentations of Deligne's `a(0)`. The retracted
historical raw comparison is deliberately not a constructor. -/
inductive A0Convention where
  | Addendum : A0Convention
  | Jorgenson : A0Convention
  deriving DecidableEq

/-- The `a(0)` value in each convention, as a function of `ζ'(−1)`.
Uses the canonical definitions from `WentworthConstants` (never redefined). -/
def a0Of : A0Convention → (ℝ → ℝ)
  | .Addendum => deligneA0
  | .Jorgenson => jorgensonA0

/-- Jorgenson's convention is the negation of the addendum's (the addendum:
"we again note the difference in sign"). -/
theorem conv_jorgenson_addendum (ζd : ℝ) :
    a0Of .Jorgenson ζd = -(a0Of .Addendum ζd) :=
  jorgenson_neg_deligne ζd

/-- Historical raw-formula arithmetic only. This is NOT a conversion
between valid metrized RR conventions or evidence of a different constant. -/
theorem conv_bose_jorgenson (ζd : ℝ) :
    boseA0 ζd = a0Of .Jorgenson ζd + 4 * Real.log (2 * Real.pi) :=
  bose_a0_vs_jorgenson ζd

/-- Historical raw-formula arithmetic versus the addendum expression only. -/
theorem conv_bose_addendum (ζd : ℝ) :
    boseA0 ζd = -(a0Of .Addendum ζd) + 4 * Real.log (2 * Real.pi) := by
  have h1 := conv_jorgenson_addendum ζd
  have h2 := conv_bose_jorgenson ζd
  linarith

/-- `a(g) = (1−g)·a(0)` in each production sign presentation. -/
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

/-- Propagation of historical raw-formula arithmetic only. No production
metric conversion is asserted; the corrected normalized constants agree. -/
theorem shift_propagation (ζd : ℝ) (g : ℕ) :
    (1 - (g : ℝ)) * boseA0 ζd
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
