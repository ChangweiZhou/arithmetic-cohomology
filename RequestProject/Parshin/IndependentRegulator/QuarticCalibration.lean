import Mathlib.Tactic

/-! Classical binary-quartic invariant arithmetic, with the invariant
discriminant normalization stated explicitly. No cycle-height identification. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IndependentRegulator

variable {K : Type*} [Field K] [CharZero K]

def binaryI (a b c d e : K) : K := 12*a*e-3*b*d+c^2
def binaryJ (a b c d e : K) : K :=
  72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
def invariantDisc (a b c d e : K) : K :=
  (4*(binaryI a b c d e)^3-(binaryJ a b c d e)^2)/27

theorem cusp_quartic_I (c : K) : binaryI 1 (-8) c (-16) (-4) = c^2-432 := by
  unfold binaryI
  ring
theorem cusp_quartic_J (c : K) :
    binaryJ 1 (-8) c (-16) (-4) = -2*c*(c^2-432) := by
  unfold binaryJ
  ring
theorem cusp_quartic_invariant_discriminant (c : K) :
    invariantDisc 1 (-8) c (-16) (-4) = -64*(c^2-432)^2 := by
  unfold invariantDisc
  rw [cusp_quartic_I, cusp_quartic_J]
  ring

theorem cusp_auxiliary_point (c : K) :
    (-2*c*(c^2-432))^2 = 4*(c^2-432)^3-27*(-64*(c^2-432)^2) := by ring

theorem cusp_short_weierstrass_point (c : K) :
    (4*(-2*c*(c^2-432)))^2 =
      (4*(c^2-432))^3-432*(-64*(c^2-432)^2) := by ring

theorem cusp_quartic_j (c : K) (h : c^2-432 ≠ 0) :
    256*(c^2-432)^3/(-64*(c^2-432)^2) = 1728-4*c^2 := by
  field_simp
  ring

theorem cusp_point_at_zero :
    ((0 : K)^2-432, -2*(0 : K)*((0 : K)^2-432)) = (-432, 0) := by
  norm_num

end ArithCoh.Parshin.IndependentRegulator
