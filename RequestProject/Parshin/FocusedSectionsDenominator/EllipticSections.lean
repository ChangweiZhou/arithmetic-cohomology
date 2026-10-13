import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic
/-! Exact points on the actual RM elliptic twist. No identification of either
point with the extracted cycle point, descent of that cycle, or height bound. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Sections
variable {K : Type*} [Field K] [CharZero K]
def eta (z : K) := 3*(z^2-48)
def source (z : K) := -z*(z^2+144)/(z^2+16)
def curve (z : K) : WeierstrassCurve K := ⟨0,0,0,9*(eta z)^2,0⟩
def x1 (z : K) := -144*z
def y1 (z k : K) := 108*k*(z^2+16)
def x2 (z : K) := -9216*z^3/(z^2+48)^2
def y2 (z k : K) := -864*k*z*(z^2+16)*(z^4-32*z^2+2304)/(z^2+48)^3

theorem first_equation (z k : K) (hz : z^2+16 ≠ 0) (hk : k^2=source z) :
    (y1 z k)^2=(x1 z)^3+9*(eta z)^2*x1 z := by
  unfold y1 x1 eta
  rw [mul_pow, mul_pow, hk]
  unfold source
  field_simp
  ring

theorem second_equation (z k : K) (hz : z^2+16 ≠ 0) (hp : z^2+48 ≠ 0)
    (hk : k^2=source z) : (y2 z k)^2=(x2 z)^3+9*(eta z)^2*x2 z := by
  unfold y2 x2 eta
  have hc : k^2*(z^2+16)= -z*(z^2+144) := by
    rw [hk]; unfold source; field_simp
  field_simp
  linear_combination (746496 : K)*z^2*(z^2+16)*(z^4-32*z^2+2304)^2*hc

theorem twist_discriminant (z : K) : (curve z).Δ= -64*(9*(eta z)^2)^3 := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem twist_nonsingular (z : K) (hs : z^2-48 ≠ 0) : (curve z).Δ ≠ 0 := by
  rw [twist_discriminant]
  unfold eta
  exact mul_ne_zero (by norm_num) (pow_ne_zero _
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hs))))

theorem first_nonsingular (z k : K) (hz : z^2+16 ≠ 0) (hs : z^2-48 ≠ 0)
    (hk : k^2=source z) : (curve z).toAffine.Nonsingular (x1 z) (y1 z k) := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (twist_nonsingular z hs)).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [curve] using first_equation z k hz hk

theorem second_nonsingular (z k : K) (hz : z^2+16 ≠ 0) (hp : z^2+48 ≠ 0)
    (hs : z^2-48 ≠ 0) (hk : k^2=source z) :
    (curve z).toAffine.Nonsingular (x2 z) (y2 z k) := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (twist_nonsingular z hs)).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [curve] using second_equation z k hz hp hk

/-- Actual Mathlib nonsingular Weierstrass points, not a pair of unchecked coordinates. -/
def R1 (z k : K) (hz : z^2+16 ≠ 0) (hs : z^2-48 ≠ 0) (hk : k^2=source z) :
    (curve z).toAffine.Point := .some (first_nonsingular z k hz hs hk)
def R2 (z k : K) (hz : z^2+16 ≠ 0) (hp : z^2+48 ≠ 0)
    (hs : z^2-48 ≠ 0) (hk : k^2=source z) : (curve z).toAffine.Point :=
  .some (second_nonsingular z k hz hp hs hk)

theorem first_not_infinity (z k : K) (hz : z^2+16 ≠ 0) (hs : z^2-48 ≠ 0)
    (hk : k^2=source z) : R1 z k hz hs hk ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _

def translatedX (z : K) := -9*(z^2-48)^2/(16*z)
def translatedY (z k : K) := -27*k*(z^2-48)^2*(z^2+16)/(64*z^2)

theorem translated_x_formula (z : K) (hz : z ≠ 0) :
    9*(eta z)^2/x1 z=translatedX z := by unfold eta x1 translatedX; field_simp; ring

theorem translated_y_formula (z k : K) (hz : z ≠ 0) :
    -9*(eta z)^2*y1 z k/(x1 z)^2=translatedY z k := by
  unfold eta x1 y1 translatedY
  field_simp
  ring

theorem translated_equation (z k : K) (hz : z ≠ 0) (hz16 : z^2+16 ≠ 0)
    (hk : k^2=source z) :
    (translatedY z k)^2=(translatedX z)^3+9*(eta z)^2*translatedX z := by
  have hc : k^2*(z^2+16)= -z*(z^2+144) := by
    rw [hk]; unfold source; field_simp
  unfold translatedY translatedX eta
  field_simp
  linear_combination (2985984 : K)*(z^2-48)^4*(z^2+16)*hc

theorem formal_parameter (z k : K) (hz : z ≠ 0) (hk : k ≠ 0)
    (hs : z^2-48 ≠ 0) (h16 : z^2+16 ≠ 0) :
    -translatedX z/translatedY z k= -4*z/(3*k*(z^2+16)) := by
  unfold translatedX translatedY
  field_simp
  ring
end ArithCoh.Parshin.FocusedSectionsDenominator.Sections
