import RequestProject.Parshin.IterationTwelve.Polynomial
import RequestProject.Parshin.HodgeUniform.Closure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve

def boundaryConstant : ℝ := 100*67108864*(999/1000)

/-- Use the existing certified one-ordered-patch constant. The bundle's
sixfold improvement is not silently substituted for a proved estimate. -/
def savingBudget : ℝ := -6*Real.log ArithCoh.Parshin.HodgeUniform.gramConstant-
  4*Real.log boundaryConstant+18*Real.log 2+36*Real.log Real.pi

/-- Strict negativity is proved using elementary log comparisons, without
floating-point estimates or an assumed numerical value of this budget. -/
theorem budget_negative {k : ℝ} (hk : 400≤k) : -72*Real.log k+savingBudget<0 := by
  have h10 : 0<Real.log (10:ℝ) := Real.log_pos (by norm_num)
  have hc := Real.log_lt_log
    (by norm_num [ArithCoh.Parshin.HodgeUniform.gramConstant] :
      0<ArithCoh.Parshin.HodgeUniform.gramConstant⁻¹)
    (by norm_num [ArithCoh.Parshin.HodgeUniform.gramConstant] :
      ArithCoh.Parshin.HodgeUniform.gramConstant⁻¹<(10:ℝ)^10)
  rw [Real.log_inv, Real.log_pow] at hc
  have h2 := Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<10)
  have hp := Real.log_lt_log Real.pi_pos (by linarith [Real.pi_lt_four] : Real.pi<10)
  have hB : 0≤Real.log boundaryConstant := Real.log_nonneg (by norm_num [boundaryConstant])
  have hK := Real.log_le_log (by norm_num : (0:ℝ)<10^2) (by nlinarith : (10:ℝ)^2≤k)
  rw [Real.log_pow] at hK
  unfold savingBudget
  norm_num only [Nat.cast_ofNat] at hc hK
  linarith

/-- The exact polynomial growth supplies the boundary estimate. Actual
Gram, Hodge/stable-model and Noether/Wilms comparisons remain visible
arguments; neither a stable curve nor a final saving is assumed. -/
theorem candidate_family_gap {k G h W D delta : ℝ} (hk : 400≤k)
    (hGram : ArithCoh.Parshin.HodgeUniform.gramConstant/k^8≤G)
    (hHodge : h+(1/2)*Real.log G≤0)
    (hStable : Real.log (100*value (k^2))≤D)
    (hNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta) :
    W-3*D < -72*Real.log k+savingBudget := by
  have hD := le_trans (log_candidate_lower hk) hStable
  have hD' : 30*Real.log k-(-Real.log boundaryConstant)≤D := by
    simpa [boundaryConstant] using hD
  have h := ArithCoh.Parshin.HodgeUniform.integer_family_gap
    (by linarith : 0<k)
    (by norm_num [ArithCoh.Parshin.HodgeUniform.gramConstant])
    hGram hHodge hD' hNoether hWilms
  unfold savingBudget
  linarith

theorem candidate_strict_saving {k G h W D delta : ℝ} (hk : 400≤k)
    (hGram : ArithCoh.Parshin.HodgeUniform.gramConstant/k^8≤G)
    (hHodge : h+(1/2)*Real.log G≤0)
    (hStable : Real.log (100*value (k^2))≤D)
    (hNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta) : W<3*D := by
  have hgap := candidate_family_gap hk hGram hHodge hStable hNoether hWilms
  have hn := budget_negative hk
  linarith

end ArithCoh.Parshin.IterationTwelve
