import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymSeparating

/-- Log norm of the tensor determinant frame F^N E^-2, divided by N.
This is a metric expression; it is not an arithmetic degree definition. -/
def normalizedPacketLog (N : ℕ) (source target : ℝ) : ℝ := target-(2/(N:ℝ))*source

theorem normalized_log_coefficient (N : ℕ) (source target a b l e f : ℝ)
    (hE : source=a*l+e) (hF : target=b*l+f) :
    normalizedPacketLog N source target=(b-(2/(N:ℝ))*a)*l+f-(2/(N:ℝ))*e := by
  simp only [normalizedPacketLog,hE,hF]
  ring

theorem separating_norm_coefficient :
    (3/2:ℝ)-(2/63)*(135/2)=-(9/14) := by norm_num

theorem separating_kernel_coefficient :
    (61/63:ℝ)*(135/2)-66=-(9/14) := by norm_num

/-- The prescribed metric is retained as an exact discrepancy, with no sign
or boundedness assumption. The equality holds at every parameter value. -/
theorem separating_prescribed_metric_identity (source quotient prescribed l e f : ℝ)
    (hE : source=(135/2)*l+e) (hF : quotient=(3/2)*l+f) :
    -normalizedPacketLog 63 source prescribed =
      (9/14)*l-(prescribed-quotient)-f+(2/63)*e := by
  simp only [normalizedPacketLog]
  linear_combination -hF+(2/63)*hE

theorem comparison_log_is_discrepancy (source kernel quotient prescribed : ℝ)
    (hiso : quotient-source+kernel=0) :
    prescribed-source+kernel=prescribed-quotient := by linarith

end ArithCoh.Parshin.PrymSeparating
