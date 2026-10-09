import RequestProject.Parshin.IterationSixteen.FixedParameter

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationFifteen

theorem patch_constant_log : Real.log patchGramConstant=
    Real.log 3-10*Real.log 2-12*Real.log 10 := by
  have hc : patchGramConstant=3/((2:ℝ)^10*10^12) := by norm_num [patchGramConstant]
  rw [hc,Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  ring

/-- The constants themselves give a strict numerical margin at every
real parameter at least 10000; no asymptotic error term is used. -/
theorem explicit_budget_margin {t : ℝ} (ht : 10000≤t) :
    -30*Real.log t+pencilBudget 0< -8*Real.log 2 := by
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : Real.log 2<Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl10 : Real.log 2<Real.log 10 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlpi : Real.log Real.pi<2*Real.log 2 := by
    calc
      _ < Real.log 4 := Real.log_lt_log Real.pi_pos Real.pi_lt_four
      _ = 2*Real.log 2 := by
        have h := Real.log_pow (2:ℝ) 2
        norm_num at h
        exact h
  have hlt : 4*Real.log 10≤Real.log t := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<10^4)
      (by norm_num;exact ht : (10:ℝ)^4≤t)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  unfold pencilBudget
  rw [patch_constant_log]
  linarith

/-- Effective conditional closure for the exact curve. The actual integral
Hodge frame, stable boundary and named arithmetic/analytic identities remain
separate inputs. No geometric identification is encoded in the conclusion. -/
theorem fixed_conditional_margin {G h W D delta : ℝ}
    (hGram : patchGramConstant/(parameter:ℝ)^3≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤0)
    (hStableDiscriminant : Real.log (discriminantCandidate (parameter:ℝ))≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta) : W-3*D< -8*Real.log 2 := by
  have ht : (10000:ℝ)≤parameter := by norm_num [parameter]
  exact lt_trans (pencil_conditional_gap ht hGram hIntegralHodge hStableDiscriminant
    hArithmeticNoether hWilms) (explicit_budget_margin ht)

end ArithCoh.Parshin.IterationSixteen
