import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.Logarithm
/-- A bounded cusp chamber turns an exponent-two error into logarithmic
proximity. Positivity excludes the singular parameter itself. -/
theorem proximity_from_error (error u C H L K : ℝ)
    (he : 0<error) (hu : 0<u) (hC : 0<C)
    (herror : error ≤ C/u^2) (hH : H ≤ Real.log u+K)
    (hL : L= -Real.log error) :
    2*H-(Real.log C+2*K) ≤ L := by
  have hb := Real.log_le_log he herror
  rw [Real.log_div (ne_of_gt hC) (ne_of_gt (sq_pos_of_pos hu)),Real.log_pow] at hb
  norm_num at hb
  linarith

theorem fourth_power_factor (x a : ℝ) :
    x^4-a^4=(x-a)*(x^3+x^2*a+x*a^2+a^3) := by ring

theorem fourth_power_error (x a B : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hxB : x ≤ B) (haB : a ≤ B) : |x^4-a^4| ≤ 4*B^3*|x-a| := by
  have hB : 0 ≤ B := hx.trans hxB
  have hsum : |x^3+x^2*a+x*a^2+a^3| ≤ 4*B^3 := by
    rw [abs_of_nonneg (by positivity)]
    have h₁ := pow_le_pow_left₀ hx hxB 3
    have h₂ := mul_le_mul (pow_le_pow_left₀ hx hxB 2) haB ha (sq_nonneg B)
    have h₃ := mul_le_mul hxB (pow_le_pow_left₀ ha haB 2) (sq_nonneg a) hB
    have h₄ := pow_le_pow_left₀ ha haB 3
    nlinarith
  rw [fourth_power_factor,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- The quartic cusp parameter, rather than only the distance to a root,
satisfies the required exponent-two bound. -/
theorem quartic_cusp_error (x a B A u : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hxB : x ≤ B) (haB : a ≤ B)
    (ha4 : a^4=432) (hu : 0<u) (hA : 0 ≤ A)
    (he : |x-a| ≤ A/u^2) : |x^4-432| ≤ (4*B^3*A)/u^2 := by
  have hB : 0 ≤ B := hx.trans hxB
  rw [← ha4]
  calc
    |x^4-a^4| ≤ 4*B^3*|x-a| := fourth_power_error x a B hx ha hxB haB
    _ ≤ 4*B^3*(A/u^2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (4*B^3*A)/u^2 := by ring
end ArithCoh.Parshin.DivisorCuspEscape.Logarithm
