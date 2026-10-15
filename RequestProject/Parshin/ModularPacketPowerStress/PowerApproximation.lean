import RequestProject.Parshin.DivisorCuspEscape.UnimodularApproximation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Approximation

/-- The unimodular construction is performed on s/t before taking powers.+The prescribed residue for k is therefore automatically a power residue. -/
theorem power_residue {R : Type*} [CommRing R] (s t r : R) (m : ℕ)
    (h : s=r*t) : s^m=r^m*t^m := by rw [h,mul_pow]

theorem power_parameter (s t : ℝ) (m : ℕ) : (s/t)^m=s^m/t^m := div_pow _ _ _

/-- Uniform elementary estimate, sufficient for the one-sided exponent
2/m. No distribution or Roth input is needed. -/
theorem cusp_error (x beta R C t : ℝ) (m : ℕ)
    (hR : 0 ≤ R) (hx : |x| ≤ R) (hb : |beta| ≤ R)
    (hC : 0 ≤ C) (ht : 0<t) (hbeta : beta^(4*m)=432)
    (happrox : |x-beta| ≤ C/t^2) :
    |(x^m)^4-432| ≤ (C*(4*m)*R^(4*m-1))/t^2 := by
  have hh := abs_pow_sub_pow_le (a:=x) (b:=beta) (n:=4*m)
  have hmax : max |x| |beta| ≤ R := max_le hx hb
  have hpow := pow_le_pow_left₀ (le_trans (abs_nonneg x) (le_max_left _ _)) hmax (4*m-1)
  have hn : (0:ℝ) ≤ (4*m:ℕ) := by positivity
  have h1 := mul_le_mul_of_nonneg_right happrox (mul_nonneg hn (pow_nonneg (le_trans (abs_nonneg x) (le_max_left |x| |beta|)) (4*m-1)))
  have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (div_nonneg hC (sq_nonneg t)) hn)
  rw [hbeta] at hh
  have hpoweq : (x^m)^4=x^(4*m) := by rw [← pow_mul]; congr 1; omega
  rw [hpoweq]
  calc
    |x^(4*m)-432| ≤ |x-beta| *(4*m:ℕ)*max |x| |beta|^(4*m-1) := hh
    _ ≤ (C/t^2)*(4*m:ℕ)*max |x| |beta|^(4*m-1) := by nlinarith [h1]
    _ ≤ (C/t^2)*(4*m:ℕ)*R^(4*m-1) := h2
    _ = (C*(4*m)*R^(4*m-1))/t^2 := by push_cast; ring

/-- Convert the elementary error estimate into the exact logarithmic
allowance used by the field-cost gate. -/
theorem logarithmic_allowance (v t error C m K : ℝ)
    (hv : 0<v) (ht : 0<t) (he : 0<error) (hC : 0<C) (hm : 0<m)
    (herr : error ≤ C/t^2) (hheight : Real.log v=m*Real.log t+K) :
    (2/m)*Real.log v-(Real.log C+(2/m)*K) ≤ -Real.log error := by
  have hh := Real.log_le_log he herr
  rw [Real.log_div (ne_of_gt hC) (pow_ne_zero _ (ne_of_gt ht)),Real.log_pow] at hh
  have hcancel : (2/m)*(m*Real.log t)=2*Real.log t := by field_simp [ne_of_gt hm]
  rw [hheight,mul_add,hcancel]
  norm_num at hh
  linarith
end ArithCoh.Parshin.ModularPacketPowerStress.Approximation
