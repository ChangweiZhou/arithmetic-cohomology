import RequestProject.Parshin.IterationSixteen.NumericalClosure
import RequestProject.Parshin.IterationSeventeen.ParameterScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The delta-only acceptance gate, with genuine exponential estimates and
no assumed Wilms bound. Arithmetic/compact-Hodge identifications stay explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ArithCoh.Parshin.IterationNineteen
open IterationFifteen IterationSixteen IterationSeventeen

theorem exp_one_rational : Real.exp 1≤(87/32:ℝ) := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

theorem exp_quarter_rational : Real.exp (1/4)≤(83/64:ℝ) := by
  have h := Real.exp_bound' (x := 1/4) (by norm_num) (by norm_num) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ] at h ⊢
  exact h

theorem elementary_log_bounds : (9/4:ℝ)<Real.log 10 ∧
    (1:ℝ)<Real.log 3 ∧ (1/2:ℝ)<Real.log 2 := by
  have he : Real.exp 1<(11/4:ℝ) := lt_of_le_of_lt exp_one_rational (by norm_num)
  have hq : Real.exp (1/4)<(13/10:ℝ) := lt_of_le_of_lt exp_quarter_rational (by norm_num)
  have hten : Real.exp (9/4)<(10:ℝ) := by
    have hsum : (9/4:ℝ)=1+1+1/4 := by ring
    rw [hsum,Real.exp_add,Real.exp_add]
    calc
      Real.exp 1*Real.exp 1*Real.exp (1/4) ≤ (87/32)*(87/32)*(83/64) := by
        gcongr <;> first | exact exp_one_rational | exact exp_quarter_rational
      _ < 10 := by norm_num
  have hthree : Real.exp 1<(3:ℝ) := lt_trans he (by norm_num)
  have htwo : Real.exp (1/2)<(2:ℝ) := by
    rw [show (1/2:ℝ)=1/4+1/4 by ring,Real.exp_add]
    calc Real.exp (1/4)*Real.exp (1/4) ≤ (83/64)*(83/64) := by
           gcongr <;> exact exp_quarter_rational
         _ < 2 := by norm_num
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hten,
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hthree,
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr htwo⟩

def deltaFreeBudget (t : ℝ) : ℝ :=
  18*Real.log t-6*Real.log patchGramConstant-
    4*Real.log (discriminantCandidate t)+12*Real.log (2*Real.pi)

/-- Uniform exact threshold for every real parameter at least 10000;
the decimal -131.196... is not used as a proof input. -/
theorem delta_free_budget_lt {t : ℝ} (ht : 10000≤t) : deltaFreeBudget t< -118 := by
  have hD := log_candidate_growth (by linarith : 10≤t)
  have hlt : 4*Real.log 10≤Real.log t := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10^4)
      (by norm_num;exact ht : (10:ℝ)^4≤t)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hlpi : Real.log Real.pi<2*Real.log 2 := by
    calc _ < Real.log 4 := Real.log_lt_log Real.pi_pos Real.pi_lt_four
         _ = 2*Real.log 2 := by
           have h := Real.log_pow (2:ℝ) 2
           norm_num at h
           exact h
  have ⟨hl10,hl3,hl2⟩ := elementary_log_bounds
  unfold deltaFreeBudget
  rw [patch_constant_log,Real.log_mul (by norm_num) Real.pi_ne_zero]
  linarith

/-- Delta-only conditional estimate. No final sign or delta estimate is a
hypothesis; the three geometric/arithmetic comparisons are separately named. -/
theorem delta_only_bound {t G h W D delta : ℝ} (ht : 10000≤t)
    (hGram : patchGramConstant/t^3≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤0)
    (hStableBoundary : Real.log (discriminantCandidate t)≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*D< -118-delta := by
  have hh := height_from_pencil_gram (by linarith : 0<t)
    patchGramConstant_pos hGram hIntegralHodge
  have hb := delta_free_budget_lt ht
  unfold deltaFreeBudget at hb
  linarith

/-- Here the local Gram estimate is produced by XVII, rather than supplied.
A genuine compact-Hodge determinant comparison is still required. -/
theorem actual_patch_delta_only_bound {G h W D delta : ℝ}
    (hCompactHodge : (actualParameterGram (parameter:ℝ) (by norm_num [parameter])).det.re≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤0)
    (hStableBoundary : logarithmicNodeLedger≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*D< -118-delta := by
  have ht : (10000:ℝ)≤parameter := by norm_num [parameter]
  apply delta_only_bound ht _ hIntegralHodge _ hArithmeticNoether
  · have hg := actual_parameter_gram_lower (parameter:ℝ) ht
    have he : patchGramConstant/(parameter:ℝ)^3=patchGramConstant*(parameter:ℝ)⁻¹^3 := by
      simp only [div_eq_mul_inv,inv_pow]
    rw [he]
    exact hg.trans hCompactHodge
  · rw [candidate_cast]
    rw [logarithmic_ledger_candidate] at hStableBoundary
    exact hStableBoundary

theorem delta_only_acceptance {G h W D delta : ℝ}
    (hCompactHodge : (actualParameterGram (parameter:ℝ) (by norm_num [parameter])).det.re≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤0)
    (hStableBoundary : logarithmicNodeLedger≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hDelta : -118<delta) : W<3*D := by
  have := actual_patch_delta_only_bound hCompactHodge hIntegralHodge hStableBoundary hArithmeticNoether
  linarith

end ArithCoh.Parshin.IterationNineteen
