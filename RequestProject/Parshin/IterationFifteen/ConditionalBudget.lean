import RequestProject.Parshin.IterationFifteen.Progression
import RequestProject.Parshin.HodgeUniform.FamilyBudget

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen

def patchGramConstant : ℝ := 3/(1024*10^12)

theorem patchGramConstant_pos : 0<patchGramConstant := by norm_num [patchGramConstant]

/-- The genuine Gram and integral-lattice comparison must be supplied by
an actual geometric construction. The exponent is derived from the bound. -/
theorem height_from_pencil_gram {t c G h C : ℝ} (ht : 0<t) (hc : 0<c)
    (hGram : c/t^3≤G) (hIntegralHodge : h+(1/2)*Real.log G≤C) :
    h≤(3/2:ℝ)*Real.log t-(1/2)*Real.log c+C := by
  have hl := Real.log_le_log (by positivity : 0<c/t^3) hGram
  rw [Real.log_div (ne_of_gt hc) (by positivity),Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith

def pencilBudget (C : ℝ) : ℝ :=
  -6*Real.log patchGramConstant+12*C-86*Real.log 2+36*Real.log Real.pi

/-- Explicit conditional closure. In particular this theorem does not
assert that the raw candidate is the stable arithmetic discriminant, nor
that the proposed three analytic branches or their Hodge comparison exist. -/
theorem pencil_conditional_gap {t G h W D delta C : ℝ} (ht : 10000≤t)
    (hGram : patchGramConstant/t^3≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤C)
    (hStableDiscriminant : Real.log (discriminantCandidate t)≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta) :
    W-3*D< -30*Real.log t+pencilBudget C := by
  have hh := height_from_pencil_gram (by linarith : 0<t)
    patchGramConstant_pos hGram hIntegralHodge
  have hD := le_trans (log_candidate_growth (by linarith : 10≤t)) hStableDiscriminant
  have hh' : h≤(3/2:ℝ)*Real.log t+(-(1/2)*Real.log patchGramConstant+C) := by linarith
  have hD' : 12*Real.log t-(-26*Real.log 2)≤D := by linarith
  have he := HodgeUniform.family_gap hh' hD' hArithmeticNoether hWilms
  unfold pencilBudget
  norm_num at he
  linarith

theorem pencil_conditional_strict {t G h W D delta C : ℝ} (ht : 10000≤t)
    (hGram : patchGramConstant/t^3≤G)
    (hIntegralHodge : h+(1/2)*Real.log G≤C)
    (hStableDiscriminant : Real.log (discriminantCandidate t)≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<delta)
    (hHeight : pencilBudget C/30≤Real.log t) : W<3*D := by
  have he := pencil_conditional_gap ht hGram hIntegralHodge hStableDiscriminant
    hArithmeticNoether hWilms
  have h30 : pencilBudget C≤30*Real.log t := by
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<30)).mp hHeight
  linarith

end ArithCoh.Parshin.IterationFifteen
