module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness

/-- A squared denominator estimate includes zero j and implies the logarithmic
half-discriminant budget with no asymptotic notation. -/
theorem sqrt_denominator_log (j d : ℝ) (hd : 1 ≤ d)
    (hj : j^2 ≤ (512000:ℝ)^2*d) :
    |j| ≤ 512000*Real.sqrt d ∧
    Real.log (1+|j|) ≤ (1/2)*Real.log d+Real.log 512001 := by
  have hd0 : 0 ≤ d := by linarith
  have hs := Real.sq_sqrt hd0
  have hs0 := Real.sqrt_nonneg d
  have hroot : 1 ≤ Real.sqrt d := by nlinarith
  have habs : |j| ≤ 512000*Real.sqrt d := by nlinarith [sq_abs j, abs_nonneg j]
  have hsum : 1+|j| ≤ 512001*Real.sqrt d := by linarith
  have hl := Real.log_le_log (by positivity : 0 < 1+|j|) hsum
  rw [Real.log_mul (by norm_num) (by linarith : Real.sqrt d ≠ 0), Real.log_sqrt hd0] at hl
  exact ⟨habs, by linarith⟩

/-- Numerical algebra for the moving rational fraction and its actual denominator. -/
theorem moving_squared_budget (P B M j d G : ℝ)
    (hP : 1 ≤ P) (hB : 1 ≤ B) (hG0 : 0 < G) (hG : G ≤ 4096)
    (hsize : |M| ≤ 5*P) (hden : d*G = B*P^2)
    (hfrac : j^2*(B*P^2)^2 = (64*M^3)^2) :
    j^2 ≤ (512000:ℝ)^2*d := by
  have hM : M^2 ≤ (5*P)^2 := by nlinarith [sq_abs M, abs_nonneg M]
  have hpow : (M^2)^3 ≤ ((5*P)^2)^3 := by gcongr
  have hBcube : 1 ≤ B^3 := by nlinarith [sq_nonneg (B-1), mul_nonneg (by linarith : 0 ≤ B-1) (show 0 ≤ B^2-1 by nlinarith)]
  have hjbase : j^2*B^2 ≤ 64000000*P^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < P^4 by positivity)).mp
    nlinarith [hfrac, hpow]
  have hgb : G ≤ 4096*B^3 := by nlinarith
  have hjpaid : j^2*G ≤ (512000:ℝ)^2*B*P^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < B^2 by positivity)).mp
    have h1 := mul_le_mul_of_nonneg_right hjbase (le_of_lt hG0)
    have h2 := mul_le_mul_of_nonneg_left hgb (show 0 ≤ 64000000*P^2 by positivity)
    nlinarith
  apply (mul_le_mul_iff_right₀ hG0).mp
  nlinarith [hden]

/-- Numerical algebra for the fixed rational fraction and its actual denominator. -/
theorem fixed_squared_budget (T D j d G : ℝ)
    (hD : 0 < D) (hT : 0 ≤ T) (hsize : T ≤ 5*D)
    (hG0 : 0 < G) (hG : G ≤ 65536) (hden : D^2 = d*G)
    (hfrac : j*D^2 = 16*T^3) :
    j^2 ≤ (512000:ℝ)^2*d := by
  have hpow : T^3 ≤ (5*D)^3 := by gcongr
  have hj : j ≤ 2000*D := by
    have hD2 : 0 < D^2 := by positivity
    nlinarith
  have hj0 : 0 ≤ j := by
    have hD2 : 0 < D^2 := by positivity
    nlinarith [pow_nonneg hT 3]
  have hj2 : j^2 ≤ 4000000*D^2 := by nlinarith
  have hd0 : 0 ≤ d := by
    by_contra hh
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hG hd0]
end ArithCoh.Parshin.CianiFullThickness
