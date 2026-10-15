import RequestProject.Parshin.AbsoluteBudgetCorestriction.AbsoluteBudget
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Logarithm

theorem costed_main_negative (u v delta C B : ℝ)
    (hu : 0<u) (hv : 0<v) (hd : delta ≠ 0) (hC : 0<C) (hB : 0<B)
    (hsign : v^72*|delta|^20 < u^80*C^144*B^9) :
    Real.log v-(5/18)*(4*Real.log u-Real.log |delta|)-2*Real.log C-Real.log B/8 < 0 := by
  have had : 0 < |delta| := abs_pos.mpr hd
  have hl := Real.log_lt_log (show 0<v^72*|delta|^20 by positivity) hsign
  have hleft : Real.log (v^72*|delta|^20)=72*Real.log v+20*Real.log |delta| := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have hright : Real.log (u^80*C^144*B^9)=80*Real.log u+144*Real.log C+9*Real.log B := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
  rw [hleft,hright] at hl
  linarith

/-- A negative main expression bounds the score strictly below its error
allowance; without an effective error estimate it is not a finite rejection. -/
theorem score_below_error (score main error : ℝ) (hscore : score ≤ main+error)
    (hmain : main<0) : score<error := by linarith

theorem reject_with_effective_error (score main error : ℝ)
    (hscore : score ≤ main+error) (hpaid : main+error<0) : score<0 := hscore.trans_lt hpaid
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Logarithm
