import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace ArithCoh.Parshin.RationalCompensation

/-- Exact ledger transport. The geometric ledger identities are explicit inputs. -/
theorem signed_residual_identity
    (H Hnum H₂ v₂log Dodd D₀₂ delta L J E₂ Psi slack : ℝ)
    (hH : H = Hnum + H₂ - v₂log)
    (hD : E₂ = H₂ - v₂log - 2 * D₀₂)
    (hPsi : Psi = J + 2 * delta + L)
    (hslack : slack = Dodd / 4 - Hnum - J) :
    H - 2 * (Dodd + D₀₂) - 2 * delta - L =
      -(7 / 4 : ℝ) * Dodd - slack + E₂ - Psi := by
  linarith

/-- The arithmetic compensation leaves a nonnegative slack. -/
theorem compensation_slack_nonnegative (Hnum J Dodd : ℝ)
    (h : Hnum + J ≤ Dodd / 4) : 0 ≤ Dodd / 4 - Hnum - J := by
  linarith

/-- Degree consequence once a Hodge metric comparison has been supplied.
This theorem does not construct the metric or prove the analytic comparison. -/
theorem height_bound_of_hodge_comparison
    (height logv kappa logNorm Hnum J Dodd C₀ : ℝ)
    (hheight : height = logv + kappa - logNorm)
    (hnorm : logv - logNorm ≤ Hnum + J + C₀)
    (hcomp : Hnum + J ≤ Dodd / 4) :
    height ≤ Dodd / 4 + kappa + C₀ := by
  linarith

/-- Signed degree estimate retaining the dyadic and delta terms. -/
theorem signed_degree_bound (height Dodd D₂ delta kappa C₀ : ℝ)
    (h : height ≤ Dodd / 4 + kappa + C₀) :
    3 * height - (Dodd + D₂ + delta) ≤
      -Dodd / 4 + 3 * kappa - D₂ - delta + 3 * C₀ := by
  linarith

end ArithCoh.Parshin.RationalCompensation
