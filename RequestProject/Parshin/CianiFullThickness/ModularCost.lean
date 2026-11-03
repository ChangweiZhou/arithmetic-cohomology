module
public import RequestProject.Parshin.CianiFullThickness.Constants
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness

private theorem normalization_log_nonneg : 0 ≤ Real.log (2*Real.pi) :=
  Real.log_nonneg (by linarith [Real.pi_gt_three])

theorem lower_period_cost (Y : ℝ) (hY : 0 < Y) (hY2 : 3/4 ≤ Y^2) :
    -6*Real.log Y ≤ 1 := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3/4) hY2
  rw [Real.log_pow] at hl
  have hi : Real.log (3/4) = -Real.log (4/3) := by
    rw [show (3/4:ℝ) = (4/3)⁻¹ by norm_num, Real.log_inv]
  have hf := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)
  rw [hi] at hl
  norm_num at hl hf
  linarith

/-- Scalar product estimate in the low-period region. Actual Fourier/product
identities and their convergent estimates must supply hDelta. -/
theorem small_period_modular_cost (A Y Δ ρ j : ℝ)
    (hY : 0 < Y) (hY2 : 3/4 ≤ Y^2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/100)
    (hDelta : -Real.log Δ ≤ 4*Real.pi+24*ρ/(1-ρ)^2)
    (hA : A = -12*Real.log (2*Real.pi)-Real.log Δ-6*Real.log Y) :
    A ≤ Real.log (1+|j|)+14 := by
  have hd : 0 < (1-ρ)^2 := by nlinarith
  have htail : 24*ρ/(1-ρ)^2 ≤ (2400/9801:ℝ) := by
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg ρ]
  have hYcost := lower_period_cost Y hY hY2
  have hp : 4*Real.pi < 88/7 := by linarith [Real.pi_lt_d4]
  have hlog : 0 ≤ Real.log (1+|j|) := Real.log_nonneg (by have := abs_nonneg j; linarith)
  have hn := normalization_log_nonneg
  have hc := small_modular_certificate
  linarith

/-- The high-period Fourier tail yields the explicit modular bound, from the
scalar E4/Delta/j identity and the stated Hodge normalization. -/
theorem large_period_modular_cost (A Y Δ E j : ℝ)
    (hY : 2 ≤ Y) (hΔ : 0 < Δ) (hE : |E-1| ≤ 240/9984)
    (hidentity : E^3 = |j| * Δ)
    (hA : A = -12*Real.log (2*Real.pi)-Real.log Δ-6*Real.log Y) :
    A ≤ Real.log (1+|j|)+14 := by
  have he : 1/2 < E := by have hh := abs_le.mp hE; have := large_modular_certificate; linarith
  have hj : 0 < |j| := by
    by_contra hh
    have : |j| = 0 := by have := abs_nonneg j; linarith
    have he0 : 0 < E := by linarith
    have he3 : 0 < E^3 := pow_pos he0 3
    rw [this] at hidentity
    nlinarith
  have hlog := congrArg Real.log hidentity
  rw [Real.log_pow, Real.log_mul (ne_of_gt hj) (ne_of_gt hΔ)] at hlog
  have hElog := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (le_of_lt he)
  have hhalf : Real.log (1/2) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hhalf] at hElog
  have hYlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hjlog := Real.log_le_log hj (show |j| ≤ 1+|j| by linarith)
  have hn := normalization_log_nonneg
  have h8 : 3*Real.log 2 < 14 := by linarith [log_cutoffs.2.1]
  norm_num at hlog
  rw [Real.log_abs] at hjlog
  linarith
end ArithCoh.Parshin.CianiFullThickness
