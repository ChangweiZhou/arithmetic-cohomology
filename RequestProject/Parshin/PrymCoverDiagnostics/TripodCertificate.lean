module
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymCoverDiagnostics

/-! A sharp sum-of-squares certificate for the rational expression computed
from the tripod Fourier network. This file does not assume or assert that a
geometric Quillen metric has this expression. The entire character-kernel to
admissible-epsilon identification must remain a visible bridge until proved. -/

def tripodM42 (a b c : ℝ) : ℝ :=
  a^4*b^2+a^4*c^2+b^4*a^2+b^4*c^2+c^4*a^2+c^4*b^2

def tripodM411 (a b c : ℝ) : ℝ := a^4*b*c+a*b^4*c+a*b*c^4

def tripodM33 (a b c : ℝ) : ℝ := a^3*b^3+a^3*c^3+b^3*c^3

def tripodM321 (a b c : ℝ) : ℝ :=
  a^3*b^2*c+a^3*b*c^2+a^2*b^3*c+a*b^3*c^2+a^2*b*c^3+a*b^2*c^3

def tripodPolynomial (a b c : ℝ) : ℝ :=
  119*tripodM42 a b c+238*tripodM411 a b c+178*tripodM33 a b c+
    494*tripodM321 a b c+672*a^2*b^2*c^2

def tripodDenominator (a b c : ℝ) : ℝ := (a+b)*(a+c)*(b+c)*(a*b+a*c+b*c)

def tripodS1 (a b c : ℝ) : ℝ := a^4*(b-c)^2+b^4*(a-c)^2+c^4*(a-b)^2

def tripodS2 (a b c : ℝ) : ℝ :=
  (a-b)^2*(a+b)+(a-c)^2*(a+c)+(b-c)^2*(b+c)

def tripodS3 (a b c : ℝ) : ℝ :=
  (a*b-a*c)^2*(a*b+a*c)+(a*b-b*c)^2*(a*b+b*c)+(a*c-b*c)^2*(a*c+b*c)

def tripodS4 (a b c : ℝ) : ℝ := c*(a-b)^2+b*(a-c)^2+a*(b-c)^2

def tripodSOS (a b c : ℝ) : ℝ :=
  55*tripodS1 a b c+110*a*b*c*tripodS2 a b c+
    15*tripodS3 a b c+58*a*b*c*tripodS4 a b c

/-- An exact polynomial identity, with every term on the right visibly nonnegative. -/
theorem tripod_polynomial_sos (a b c : ℝ) :
    tripodPolynomial a b c-(311/4)*(a+b+c)*tripodDenominator a b c =
      (3/4)*tripodSOS a b c := by
  unfold tripodPolynomial tripodM42 tripodM411 tripodM33 tripodM321 tripodDenominator
    tripodSOS tripodS1 tripodS2 tripodS3 tripodS4
  ring

theorem tripod_sos_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ tripodSOS a b c := by
  unfold tripodSOS tripodS1 tripodS2 tripodS3 tripodS4
  positivity

theorem tripod_denominator_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < tripodDenominator a b c := by
  unfold tripodDenominator
  positivity

theorem tripod_polynomial_sharp_lower {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (311/4)*(a+b+c)*tripodDenominator a b c ≤ tripodPolynomial a b c := by
  have hid := tripod_polynomial_sos a b c
  have hp := tripod_sos_nonneg ha hb hc
  linarith

def tripodRationalDefect (a b c : ℝ) : ℝ :=
  -16*tripodPolynomial a b c/(43*tripodDenominator a b c)

/-- This is a proved bound on the explicit rational network expression.
No final sign estimate is supplied as a hypothesis. -/
theorem tripod_rational_defect_upper {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodRationalDefect a b c ≤ -(1244/43)*(a+b+c) := by
  have hp := tripod_polynomial_sharp_lower ha.le hb.le hc.le
  have hd : 0 < 43*tripodDenominator a b c := by
    exact mul_pos (by norm_num) (tripod_denominator_pos ha hb hc)
  unfold tripodRationalDefect
  apply (div_le_iff₀ hd).mpr
  nlinarith

theorem tripod_rational_defect_neg {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodRationalDefect a b c < 0 := by
  have h := tripod_rational_defect_upper ha hb hc
  have hn : -(1244/43:ℝ)*(a+b+c) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (by linarith)
  exact h.trans_lt hn

theorem tripod_rational_defect_equal_lengths {ell : ℝ} (hell : ell ≠ 0) :
    tripodRationalDefect ell ell ell = -(3732/43)*ell := by
  unfold tripodRationalDefect tripodPolynomial tripodM42 tripodM411 tripodM33 tripodM321
    tripodDenominator
  field_simp
  ring

/-- Sharpness follows from the actual equal-length specialization of the rational expression. -/
theorem tripod_rational_defect_sharp {ell : ℝ} (hell : 0 < ell) :
    tripodRationalDefect ell ell ell = -(1244/43)*(ell+ell+ell) := by
  rw [tripod_rational_defect_equal_lengths hell.ne']
  ring

end ArithCoh.Parshin.PrymCoverDiagnostics
