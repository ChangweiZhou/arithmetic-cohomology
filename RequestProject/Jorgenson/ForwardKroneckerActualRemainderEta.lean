module

public import RequestProject.Jorgenson.ForwardKroneckerRealComplexRowComparison
public import RequestProject.Jorgenson.ForwardSquareEtaLambertBridge
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Genuine square Kronecker remainder at s=1 in terms of eta(i)

The REAL original spectral row has already been shown equal to the
COMPLEX cotangent row at s=1, with the true integral pi/m removed.
The eta(i) q-product has independently been derived from Mathlib's
modular eta and the absolutely convergent Lambert series.

This file combines those two genuine producers. No assertion about
the full Epstein zeta Laurent constant is included, since that still
requires the original Epstein decomposition and Riemann-zeta/Gamma
finite-part evaluation.

No compilation or CI was run; source-level proof candidate.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- The squared real q-nome of a positive integer spectral row is the
actual Mathlib eta(i) q-series term with the SAME integer exponent. -/
theorem kronecker_nome_positiveIndex (n : ℕ) :
    kroneckerNome ((n : ℝ) + 1) = squareEtaNome ^ (n + 1) := by
  unfold kroneckerNome squareEtaNome
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The original actual residual series, after the genuine continuum
subtraction, is exactly four pi times the Lambert series. -/
theorem actualSquareKroneckerRemainder_one_eq_lambert :
    actualSquareKroneckerRemainder 1 =
      4 * Real.pi *
        (∑' n : ℕ, squareEtaNome ^ (n + 1) /
          ((n + 1 : ℕ) * (1 - squareEtaNome ^ (n + 1)))) := by
  have hrow (n : ℕ) :
      actualRealRowResidual ((n : ℝ) + 1) 1 =
        (2 * Real.pi) *
          (squareEtaNome ^ (n + 1) /
            ((n + 1 : ℕ) * (1 - squareEtaNome ^ (n + 1)))) := by
    rw [actualRealRowResidual_one_eq_nome
      ((n : ℝ) + 1) (by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith)]
    have hq := kronecker_nome_positiveIndex n
    change Real.exp (-2 * Real.pi * ((n : ℝ) + 1)) =
      squareEtaNome ^ (n + 1) at hq
    rw [hq]
    push_cast
    ring
  calc
    actualSquareKroneckerRemainder 1 =
        2 * (∑' n : ℕ,
          (2 * Real.pi) *
            (squareEtaNome ^ (n + 1) /
              ((n + 1 : ℕ) * (1 - squareEtaNome ^ (n + 1))))) := by
      unfold actualSquareKroneckerRemainder
      congr 1
      apply tsum_congr
      intro n
      exact hrow n
    _ = _ := by
      rw [tsum_mul_left]
      ring

/-- The *actual* original real row correction has its exact eta(i)
value. Neither the Lambert identity nor the eta factor is an input
scalar: both were derived from the corresponding infinite series. -/
theorem actualSquareKroneckerRemainder_one_eq_eta :
    actualSquareKroneckerRemainder 1 =
      -4 * Real.pi * Real.log ‖ModularForm.eta Complex.I‖ -
        Real.pi ^ 2 / 3 := by
  let L : ℝ := ∑' n : ℕ, squareEtaNome ^ (n + 1) /
    ((n + 1 : ℕ) * (1 - squareEtaNome ^ (n + 1)))
  have hL : L = -Real.log ‖ModularForm.eta Complex.I‖ -
      Real.pi / 12 := by
    have h := squareEta_log_norm_eq_lambert
    dsimp only [L] at *
    linarith
  rw [actualSquareKroneckerRemainder_one_eq_lambert]
  change 4 * Real.pi * L = _
  rw [hL]
  ring

end ArithCoh.Jorgenson.ForwardKronecker
