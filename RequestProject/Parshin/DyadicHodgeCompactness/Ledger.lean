import RequestProject.Parshin.RationalCompensation.Residual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicHodgeCompactness

/-- Exact cancellation after the genuine determinant transition and normalized
valuation comparison have supplied the equation for mu. -/
theorem denominator_cancellation (mu denominatorOrder infinityOrder : ℝ)
    (h : mu = denominatorOrder * Real.log 2 + infinityOrder) :
    mu - denominatorOrder * Real.log 2 = infinityOrder := by linarith

/-- The finite integral chart has no denominator correction. -/
theorem integral_chart_cancellation (mu : ℝ) : mu - 0 * Real.log 2 = mu := by ring

/-- Sharp residual ledger, retaining the favorable odd and dyadic terms.
The height estimate, stable Hodge bound, and delta lower bound are inputs. -/
theorem fixed_pencil_residual (height Dodd D₂ delta kappa C₀ M A : ℝ)
    (hh : height ≤ Dodd / 4 + kappa + C₀)
    (hk : |kappa| ≤ 3*M*Real.log 2)
    (hd : -6*A ≤ delta) :
    3*height-(Dodd+D₂)-delta ≤
      -Dodd/4-D₂+(3*C₀+9*M*Real.log 2+6*A) := by
  have hku := le_trans (le_abs_self kappa) hk
  nlinarith

/-- Qualitative fixed-pencil inequality with the package's constant.
No theorem about Wilms's delta invariant is declared here. -/
theorem fixed_pencil_thickness_bound (height Dodd D₂ delta kappa C₀ M A : ℝ)
    (hh : height ≤ Dodd / 4 + kappa + C₀)
    (hk : |kappa| ≤ 3*M*Real.log 2)
    (hd : -6*A ≤ delta) (ho : 0 ≤ Dodd) (h₂ : 0 ≤ D₂) :
    3*height ≤ Dodd+D₂+delta+(3*C₀+9*M*Real.log 2+6*A) := by
  have h := fixed_pencil_residual height Dodd D₂ delta kappa C₀ M A hh hk hd
  linarith

/-- Frame scalar calculation; its geometric residue interpretation is separate. -/
theorem residue_scalar {K : Type*} [Field K] (nu a : K) (h : a*nu^2=1) :
    a*nu^3=nu := by calc
      a*nu^3 = (a*nu^2)*nu := by ring
      _ = nu := by rw [h]; ring

end ArithCoh.Parshin.DyadicHodgeCompactness
