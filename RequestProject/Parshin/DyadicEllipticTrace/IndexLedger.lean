import RequestProject.Parshin.RationalCompensation.Residual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicEllipticTrace

/-- Exact determinant order with the factor 4 retained. -/
theorem determinant_order (d d₀ dminus dplus theta : ℝ)
    (h : 2+d=d₀+dminus+dplus+theta) : d=d₀+dminus+dplus+theta-2 := by linarith

theorem integral_parameter_correction (d theta : ℝ)
    (h : d=(-1)+(-5/4)+(-5/4)+theta-2) : d=-11/2+theta := by linarith

theorem denominator_parameter_correction (d k theta : ℝ)
    (h : d=(-1)+(-3/2+k/2)+(-3/2+k/2)+theta-2) : d-k=-6+theta := by linarith

/-- The claimed numerical interval, conditional on the actual determinant
index formula and its geometric bound. It does not create a stable lattice. -/
theorem dyadic_interval (kappa theta : ℝ) (ht : 0 ≤ theta ∧ theta ≤ 3)
    (h : kappa=(-11/2+theta)*Real.log 2 ∨ kappa=(-6+theta)*Real.log 2) :
    -6*Real.log 2 ≤ kappa ∧ kappa ≤ -(5/2)*Real.log 2 := by
  have hl : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  rcases h with h | h <;> constructor <;> nlinarith

theorem improved_height (height Dodd kappa C₀ : ℝ)
    (hh : height ≤ Dodd/4+kappa+C₀) (hk : kappa ≤ -(5/2)*Real.log 2) :
    height ≤ Dodd/4+C₀-(5/2)*Real.log 2 := by linarith

theorem improved_residual (height Dodd D₂ delta C₀ : ℝ)
    (hh : height ≤ Dodd/4+C₀-(5/2)*Real.log 2) :
    3*height-(Dodd+D₂+delta) ≤
      -Dodd/4-D₂-delta+3*C₀-(15/2)*Real.log 2 := by linarith

/-- Negative sign of equation differential order under Weierstrass scaling. -/
theorem differential_order_sign (d delta scaling : ℝ)
    (hdelta : delta=12*scaling) (hd : d = -scaling) : d = -delta/12 := by linarith

/-- Normalize the rank-three length budget by a positive ramification index. -/
theorem normalized_index_bound (length ramification : ℝ) (he : 0 < ramification)
    (hl : 0 ≤ length) (hu : length ≤ 3*ramification) :
    0 ≤ length/ramification ∧ length/ramification ≤ 3 := by
  exact ⟨div_nonneg hl (le_of_lt he), (div_le_iff₀ he).mpr hu⟩

end ArithCoh.Parshin.DyadicEllipticTrace
