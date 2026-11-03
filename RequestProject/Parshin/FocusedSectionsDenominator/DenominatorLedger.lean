import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Normalized six-label accounting. Geometric thicknesses are explicit inputs,
not consequences of these scalar identities. The score is a selected subtotal. -/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Ledger

def labelWeight : ℚ := 1/6
def tricuspidalContribution : ℚ := labelWeight*3*(1/2)
def newCuspContribution : ℚ := 2*labelWeight

theorem normalized_weights : 6*labelWeight=1 := by norm_num [labelWeight]
theorem previous_contribution : tricuspidalContribution=1/4 := by
  norm_num [tricuspidalContribution,labelWeight]
theorem new_contribution : newCuspContribution=1/3 := by
  norm_num [newCuspContribution,labelWeight]
theorem complete_large_prime_coefficient : tricuspidalContribution+newCuspContribution=7/12 := by
  norm_num [tricuspidalContribution,newCuspContribution,labelWeight]

def logsum : ℝ := Real.log 17+Real.log 90040339
def selectedD1 : ℝ := (7/12)*logsum
def newD1 : ℝ := logsum/3
def movingGain : ℝ := Real.log (229*1091*11471254229291)
def boundarySubtotal : ℝ := movingGain-4*selectedD1

theorem new_score_penalty : -4*newD1= -(4/3)*logsum := by unfold newD1; ring
theorem identified_score_penalty : -4*selectedD1= -(7/3)*logsum := by unfold selectedD1; ring
theorem exact_integer_margin :
    (229*1091*11471254229291 : ℕ)^3 < (17*90040339 : ℕ)^7 := by decide +kernel

theorem boundary_subtotal_negative : boundarySubtotal < 0 := by
  have hpow : (229*1091*11471254229291 : ℝ)^3 < (17*90040339 : ℝ)^7 := by
    exact_mod_cast exact_integer_margin
  have hlog : Real.log ((229*1091*11471254229291 : ℝ)^3) <
      Real.log ((17*90040339 : ℝ)^7) := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (17:ℝ)≠0)
    (by norm_num : (90040339:ℝ)≠0)] at hlog
  norm_num at hlog
  unfold boundarySubtotal movingGain selectedD1 logsum
  linarith

/-- The two unresolved labels at 17 contribute an unknown nonnegative amount. -/
theorem small_prime_lower_bound (unknown : ℝ) (h : 0 ≤ unknown) :
    (7/12)*Real.log 17 ≤ (7/12)*Real.log 17+unknown := by linarith

/-- Converting geometry into a complete large-prime ledger requires all six
local thicknesses. This interface does not assume any global BMY bound. -/
theorem six_label_ledger (d : Fin 6 → ℚ)
    (h0 : d 0=3/2) (h1 : d 1=0) (h2 : d 2=0) (h3 : d 3=0)
    (h4 : d 4=1) (h5 : d 5=1) :
    labelWeight*(d 0+d 1+d 2+d 3+d 4+d 5)=7/12 := by
  rw [h0,h1,h2,h3,h4,h5]
  norm_num [labelWeight]
end ArithCoh.Parshin.FocusedSectionsDenominator.Ledger
