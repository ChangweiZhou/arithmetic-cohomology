module

public import RequestProject.Archimedean.WentworthConstants_Identities
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth W08 Theorem 1.3 — reverse sweep, terminal coefficient gate

This is the *backwards* endpoint of the proof.  Unlike `wCg` (the
closed-form expression), `actualC : ℕ → ℝ` below is an independently
supplied genus-indexed constant.  It is NEVER defined to equal `wCg`.

The analytic inputs are visible:
* actual surface relation δ(M) + 6 log Q(M) = actualC(g);
* separating δ degeneration;
* separating log Q degeneration (Proposition 5.1);
* formal genus-zero extrapolation and actual genus-one anchor.

A nontrivial filter is necessary when using uniqueness of asymptotic
limits.  This file does not assume a target coefficient identity.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open ArithCoh.Archimedean.Wentworth
open Filter

/-- The coefficient formula predicts the genus-zero value. -/
theorem reverse_wCg_zero (ζd : ℝ) :
    wCg ζd 0 = wC0 ζd := by
  simp [wCg]

/-- The precise affine recursion predicted by W08 Theorem 1.3. -/
theorem reverse_wCg_succ (ζd : ℝ) (g : ℕ) :
    wCg ζd (g + 1) = wCg ζd g + wC1 - wC0 ζd := by
  simp only [wCg, Nat.cast_add, Nat.cast_one]
  ring

/-- The final genus computation, with the separating recurrence and the two
anchors explicitly required of an *independently constructed* constant.

This is algebra, not an assertion that the recurrence/anchors have been
established geometrically.  In particular no hypothesis states `actualC = wCg`.
-/
theorem coefficient_from_splitting (ζd : ℝ) (actualC : ℕ → ℝ)
    (hzero : actualC 0 = wC0 ζd)
    (hone : actualC 1 = wC1)
    (hsplit : ∀ (g₁ g₂ : ℕ), 0 < g₁ → 0 < g₂ →
      actualC (g₁ + g₂) = actualC g₁ + actualC g₂ - actualC 0)
    (g : ℕ) :
    actualC g = wCg ζd g := by
  have hrec : ∀ k : ℕ,
      actualC (k + 1) = actualC k + actualC 1 - actualC 0 := by
    intro k
    cases k with
    | zero =>
        simp only [Nat.zero_add]
        ring
    | succ k =>
        simpa only [Nat.add_one] using
          hsplit (k + 1) 1 (by omega) (by omega)
  induction g with
  | zero =>
      simpa only [reverse_wCg_zero] using hzero
  | succ k ih =>
      calc
        actualC (k + 1) =
            actualC k + actualC 1 - actualC 0 := hrec k
        _ = wCg ζd k + wC1 - wC0 ζd := by
          rw [ih, hone, hzero]
        _ = wCg ζd (k + 1) := (reverse_wCg_succ ζd k).symm

/-- A pointwise family-wise version of W08 equation (1.1), written additively.
The input constant remains independent of the modeled invariants. -/
def GenusConstantRelation (actualC : ℕ → ℝ) (g : ℕ)
    (delta logQ : ℝ) : Prop :=
  delta + 6 * logQ = actualC g

/-- Reverse step from W08 Proposition 5.1 and Theorem 1.7 to the
separating-genus recurrence.

`deltaT` and `logQT` represent the actual degenerating invariants,
`L` is log|t| in a plumbing parameter, and `F` is the approach-to-node
filter.  The limits carry *no* target coefficient equality.

The leading logarithms cancel solely because A_delta = 6 A_Q.
The residual of deltaT + A_delta*log|t| tends to delta_plus+delta_minus; the log Q residual
tends to logQ_plus+logQ_minus - c0/6.

This theorem isolates, rather than proves, the geometric identifications,
asymptotic limits, and genus-only normalization.
-/
theorem splitting_from_delta_and_logQ_limits
    {α : Type*} (F : Filter α) [NeBot F]
    (ζd : ℝ) (actualC : ℕ → ℝ) (g₁ g₂ : ℕ)
    (deltaPlus deltaMinus logQPlus logQMinus : ℝ)
    (deltaT logQT L : α → ℝ)
    (A_delta A_Q : ℝ)
    (hcoeff : A_delta = 6 * A_Q)
    (hplus : GenusConstantRelation actualC g₁ deltaPlus logQPlus)
    (hminus : GenusConstantRelation actualC g₂ deltaMinus logQMinus)
    (hfamily : ∀ t, GenusConstantRelation actualC (g₁ + g₂)
      (deltaT t) (logQT t))
    (hdelta : Tendsto (fun t => deltaT t + A_delta * L t) F
      (nhds (deltaPlus + deltaMinus)))
    (hQ : Tendsto (fun t => logQT t - A_Q * L t) F
      (nhds (logQPlus + logQMinus - wC0 ζd / 6))) :
    actualC (g₁ + g₂) =
      actualC g₁ + actualC g₂ - wC0 ζd := by
  have hSix : Tendsto (fun _ : α => (6 : ℝ)) F (nhds 6) :=
    tendsto_const_nhds
  have hscale : Tendsto
      (fun t => (6 : ℝ) * (logQT t - A_Q * L t)) F
      (nhds (6 * (logQPlus + logQMinus - wC0 ζd / 6))) := by
    exact hSix.mul hQ
  have hsum := hdelta.add hscale
  have hpoint (t : α) :
      (deltaT t + A_delta * L t) +
          6 * (logQT t - A_Q * L t) = actualC (g₁ + g₂) := by
    calc
      _ = deltaT t + 6 * logQT t := by
        rw [hcoeff]
        ring
      _ = actualC (g₁ + g₂) := hfamily t
  have hfun :
      (fun t : α => (deltaT t + A_delta * L t) +
        6 * (logQT t - A_Q * L t)) =
          (fun _ : α => actualC (g₁ + g₂)) := by
    funext t
    exact hpoint t
  have hlimit : Tendsto
      (fun _ : α => actualC (g₁ + g₂)) F
      (nhds ((deltaPlus + deltaMinus) +
        6 * (logQPlus + logQMinus - wC0 ζd / 6))) := by
    simpa only [hfun] using hsum
  have hconstant : Tendsto
      (fun _ : α => actualC (g₁ + g₂)) F
      (nhds (actualC (g₁ + g₂))) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hconstant hlimit
  dsimp only [GenusConstantRelation] at hplus hminus
  linarith

end ArithCoh.Archimedean.WentworthReverse
