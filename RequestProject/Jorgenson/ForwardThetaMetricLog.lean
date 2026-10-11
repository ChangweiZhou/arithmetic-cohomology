module

public import RequestProject.Jorgenson.ForwardThetaRemainder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Jorgenson forward: from a proved theta-error bound to a logarithmic metric bound

This consumes the genuine absolutely summable complex genus-two theta
from ForwardThetaRemainder and proves a quantitative, nonvanishing
zero-characteristic theta-norm comparison.  The small-error assumption
is an explicit numerical inequality between the previously derived
Gaussian remainder and the genuine lower-genus theta constant.

This source is uncompiled. No Fay plumbing-family theorem or spin
characteristic transport is silently assumed.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The elementary logarithmic Lipschitz estimate on the positive real line. -/
theorem log_sub_log_le_fraction (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  calc
    Real.log x - Real.log y ≤ x / y - 1 := h
    _ = (x - y) / y := by field_simp [hy.ne']; ring

/-- If the relative error is at most 1/2, logarithms are stable with
an explicit constant. There is no analytic axiom or derivative input. -/
theorem log_abs_diff_le_of_small_error (x y ε : ℝ)
    (hy : 0 < y) (hε : 0 ≤ ε)
    (hsmall : 2 * ε ≤ y) (hxy : |x - y| ≤ ε) :
    |Real.log x - Real.log y| ≤ 2 * ε / y := by
  have hparts := abs_le.mp hxy
  have hx : 0 < x := by linarith
  have htwox : y ≤ 2 * x := by linarith
  have hup : Real.log x - Real.log y ≤ 2 * ε / y := by
    calc
      _ ≤ (x - y) / y := log_sub_log_le_fraction x y hx hy
      _ ≤ ε / y := div_le_div_of_nonneg_right hparts.2 hy.le
      _ ≤ 2 * ε / y := div_le_div_of_nonneg_right (by linarith) hy.le
  have hdown : Real.log y - Real.log x ≤ 2 * ε / y := by
    have hfrac : ε / x ≤ (2 * ε) / y := by
      apply (div_le_div_iff₀ hx hy).mpr
      nlinarith [mul_nonneg hε (sub_nonneg.mpr htwox)]
    calc
      _ ≤ (y - x) / x := log_sub_log_le_fraction y x hy hx
      _ ≤ ε / x := div_le_div_of_nonneg_right (by linarith) hx.le
      _ ≤ 2 * ε / y := hfrac
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Pure real normalization: the factor from det(Im Ω)=a*kappa. -/
theorem log_theta_scalar_norm_le (a κ x y ε : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hy : 0 < y)
    (hε : 0 ≤ ε) (hsmall : 2 * ε ≤ y)
    (hxy : |x - y| ≤ ε) :
    |-(Real.log (Real.sqrt (a * κ) * x ^ 2)) +
        Real.log (Real.sqrt a * y ^ 2) + Real.log κ / 2| ≤
      4 * ε / y := by
  have hx : 0 < x := by
    have hh := abs_le.mp hxy
    linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hfirst : Real.log (Real.sqrt (a * κ) * x ^ 2) =
      Real.log (Real.sqrt a) + Real.log (Real.sqrt κ) +
        2 * Real.log x := by
    rw [Real.sqrt_mul ha.le]
    rw [Real.log_mul (mul_ne_zero hsa.ne' hsk.ne') (pow_ne_zero 2 hx.ne')]
    rw [Real.log_mul hsa.ne' hsk.ne', Real.log_pow]
    ring
  have hsecond : Real.log (Real.sqrt a * y ^ 2) =
      Real.log (Real.sqrt a) + 2 * Real.log y := by
    rw [Real.log_mul hsa.ne' (pow_ne_zero 2 hy.ne'), Real.log_pow]
    ring
  have hlog := log_abs_diff_le_of_small_error x y ε hy hε hsmall hxy
  calc
    |-(Real.log (Real.sqrt (a * κ) * x ^ 2)) +
        Real.log (Real.sqrt a * y ^ 2) + Real.log κ / 2| =
        |2 * (Real.log y - Real.log x)| := by
          rw [hfirst, hsecond, Real.log_sqrt hκ.le]
          congr 1
          ring
    _ = 2 * |Real.log x - Real.log y| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← abs_neg (Real.log x - Real.log y)]
      congr 1
      ring
    _ ≤ 2 * (2 * ε / y) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 4 * ε / y := by ring

/-- Reuses the explicit Gaussian error bound from ForwardThetaRemainder. -/
def thetaRemainderRadius (a κ : ℝ) : ℝ :=
  2 * transverseGaussianConstant a *
    (Real.exp (-Real.pi * κ) / (1 - Real.exp (-Real.pi * κ * 3)))

theorem thetaRemainderRadius_nonneg (a κ : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) :
    0 ≤ thetaRemainderRadius a κ := by
  have hC := transverseGaussianConstant_nonneg a ha
  have hden : 0 < 1 - Real.exp (-Real.pi * κ * 3) := by
    apply sub_pos.mpr
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos hκ]
  unfold thetaRemainderRadius
  exact mul_nonneg (mul_nonneg (by norm_num) hC)
    (div_nonneg (Real.exp_pos _).le hden.le)

/-- THE FORWARD METRIC INTERFACE: genuine genus-two theta sum and
positive squared determinant metric, with explicit nonvanishing radius.
No limiting period family is assumed or asserted. -/
theorem pinchingThetaMetric_log_bound
    (B c w : ℂ) (a d κ : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + κ)
    (ha : 0 < a) (hκ : 0 < κ)
    (hz0 : jacobiTheta₂ 0 B ≠ 0)
    (hsmall : 2 * thetaRemainderRadius a κ ≤ ‖jacobiTheta₂ 0 B‖) :
    |-(Real.log (Real.sqrt (a * κ) *
       ‖∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1‖ ^ 2)) +
      Real.log (Real.sqrt a * ‖jacobiTheta₂ 0 B‖ ^ 2) + Real.log κ / 2| ≤
      4 * thetaRemainderRadius a κ / ‖jacobiTheta₂ 0 B‖ := by
  have hz0pos : 0 < ‖jacobiTheta₂ 0 B‖ := norm_pos_iff.mpr hz0
  have hdiff :
      |‖∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1‖ -
          ‖jacobiTheta₂ 0 B‖| ≤ thetaRemainderRadius a κ := by
    exact (abs_norm_sub_norm_le _ _).trans (by
      simpa only [thetaRemainderRadius] using
        pinchingTheta_sub_normalization_bound B c w a d κ hB hc hw ha hκ)
  exact log_theta_scalar_norm_le a κ
    ‖∑' p : ℤ × ℤ, pinchingTerm B c w p.2 p.1‖
    ‖jacobiTheta₂ 0 B‖ (thetaRemainderRadius a κ)
    ha hκ hz0pos (thetaRemainderRadius_nonneg a κ ha hκ) hsmall hdiff

end ArithCoh.Jorgenson.ForwardThetaGaussian
