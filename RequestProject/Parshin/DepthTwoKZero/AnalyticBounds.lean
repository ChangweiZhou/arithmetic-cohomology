import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.BigOperators
import RequestProject.Parshin.DepthTwoKZero.ThetaData
import RequestProject.Parshin.DepthTwoKZero.Period
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoKZero

theorem exponential_lower_small : (16:ℝ)<Real.exp (27/8) := by
 have h : (16:ℝ)<∑ j ∈ Finset.range 4, (27/8:ℝ)^j/(j.factorial:ℝ) := by
  norm_num [Finset.sum_range_succ]
 exact h.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 4)

theorem exponential_lower_large : (230400:ℝ)<Real.exp (867/64) := by
 have h : (230400:ℝ)<∑ j ∈ Finset.range 31, (867/64:ℝ)^j/(j.factorial:ℝ) := by
  norm_num [Finset.sum_range_succ]
 exact h.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 31)

def tailEnvelope : ℝ :=
 216*Real.exp (-Real.pi*(17/2)^2/16)/(1-Real.exp (-18*Real.pi/16))

/-- This verifies the numerical tail-envelope inequality. The preceding
Gaussian-sum estimate that bounds the actual theta tail by this envelope
is still an analytic input. -/
theorem tail_envelope_small : tailEnvelope<(1/1000:ℝ) := by
 have ha : Real.exp (-Real.pi*(17/2)^2/16)<(1/230400:ℝ) := by
  calc
   _ ≤ Real.exp (-(867/64)) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
   _ < _ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<230400) exponential_lower_large
 have hb : Real.exp (-18*Real.pi/16)<(1/16:ℝ) := by
  calc
   _ ≤ Real.exp (-(27/8)) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
   _ < _ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<16) exponential_lower_small
 unfold tailEnvelope
 apply (div_lt_iff₀ (by linarith : 0<1-Real.exp (-18*Real.pi/16))).mpr
 linarith

theorem tail_from_gaussian_estimate (error : ℝ) (h : error≤tailEnvelope) :
 error<(1/1000:ℝ) := h.trans_lt tail_envelope_small

theorem imaginary_period_gap (x y z : ℝ) (h : x≠0 ∨ y≠0 ∨ z≠0) :
 (x^2+y^2+z^2)/16 <
 (2*x^2+2*x*y+4*x*z+2*y^2+4*y*z+4*z^2)/8 := by
 have hh := positive_lower_form x y z h
 linarith

end ArithCoh.Parshin.DepthTwoKZero
