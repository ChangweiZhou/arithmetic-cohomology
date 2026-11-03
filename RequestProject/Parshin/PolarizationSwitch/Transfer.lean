import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Ordinary Arakelov score algebra. All geometric/metric/field comparisons
are explicit hypotheses; no unconstructed curve or unknown cost is assigned zero.
-/
set_option autoImplicit false
namespace ArithCoh.Parshin.PolarizationSwitch

def ordinaryScore (W D δ d : ℝ) : ℝ := W-3*(D+δ)-3*d
def heightScore (h D δ d c : ℝ) : ℝ := 12*h-4*(D+δ)-3*d+c

theorem noether_score {W h D δ d c : ℝ}
    (hNoether : 12*h = W+D+δ-c) :
    ordinaryScore W D δ d = heightScore h D δ d c := by
  unfold ordinaryScore heightScore
  linarith

theorem exact_score_transfer (h h' D D' δ δ' d d' c : ℝ) :
    heightScore h' D' δ' d' c-heightScore h D δ d c =
      12*(h'-h)+4*(D-D')-4*(δ'-δ)-3*(d'-d) := by
  unfold heightScore
  ring

/-- Exact gate: field, boundary and metric costs remain in the expression. -/
theorem improvement_gate (h h' D D' δ δ' d d' c required : ℝ) :
    required ≤ heightScore h' D' δ' d' c-heightScore h D δ d c ↔
      required+4*(δ'-δ)+3*(d'-d)-12*(h'-h) ≤ 4*(D-D') := by
  rw [exact_score_transfer]
  constructor <;> intro hh <;> linarith

theorem fixed_degree_lower_allowance {h h' D D' δ δ' d d' c : ℝ}
    (hIsogeny : |h'-h| ≤ Real.log 64/2) :
    4*(D-D')-4*(δ'-δ)-3*(d'-d)-6*Real.log 64 ≤
      heightScore h' D' δ' d' c-heightScore h D δ d c := by
  have lower := (abs_le.mp hIsogeny).1
  rw [exact_score_transfer]
  linarith

theorem reject_consumed_saving {h h' D D' δ δ' d d' c : ℝ}
    (hIsogeny : |h'-h| ≤ Real.log 64/2)
    (hCost : 4*(D-D') ≤ 4*(δ'-δ)+3*(d'-d)) :
    heightScore h' D' δ' d' c-heightScore h D δ d c ≤ 6*Real.log 64 := by
  have upper := (abs_le.mp hIsogeny).2
  rw [exact_score_transfer]
  linarith

theorem leading_saving (T : ℝ) : -(8/3)*T+4*((2/3)*T) = 0 := by ring

/-- If a relative prime-to-characteristic isogeny identifies the two Hodge
degrees, the genus-three divisor relation charges removed separating boundary
to new hyperelliptic contact (or another boundary component). These are actual
class-equality hypotheses, not an assumption that the new contact is harmless. -/
theorem contact_transfer {hodge H H' D0 D0' D1 D1' : ℝ}
    (oldClass : 9*hodge = H+D0+3*D1)
    (newClass : 9*hodge = H'+D0'+3*D1') :
    H'-H = (D0-D0')+3*(D1-D1') := by linarith

theorem cusp_line_contact_after_erasure {H' : ℝ}
    (newClass : 9*(1/3 : ℝ) = H'+0+3*0) : H' = 3 := by linarith

/-- Finite 3-adic discriminant-exponent savings cannot change a linear term. -/
theorem exponent_saving (log2 log3 logA : ℝ) :
    (9/4)*((2/3)*logA+(11/6)*log2+(7/6)*log3)-
      (9/4)*((2/3)*logA+(11/6)*log2+(3/6)*log3) = (3/2)*log3 := by ring

end ArithCoh.Parshin.PolarizationSwitch
