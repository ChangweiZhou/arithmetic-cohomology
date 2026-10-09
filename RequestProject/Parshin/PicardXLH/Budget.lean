import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLH

/-- Conditional consumer of the arithmetic Hodge-degree and Noether identities.
The actual modular section and metric realization are not claimed built. -/
theorem exact_defect_budget (h W D delta I A : ℝ)
    (hchi : 18*h=2*I+2*D-A)
    (hN : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*(D+delta)=(4/3)*(I-2*D)-(2/3)*A-4*delta+12*Real.log (2*Real.pi) := by
  linear_combination -hN+(2/3)*hchi

/-- The surplus identity after the externally supplied Horikawa/divisor
comparison, with the two boundary types kept distinct. -/
theorem finite_surplus (I H D D0 D1 : ℝ)
    (hI : I=H+2*D1) (hD : D=D0+D1) : I-2*D=H-2*D0 := by
  rw [hI,hD]
  ring

end ArithCoh.Parshin.PicardXLH
