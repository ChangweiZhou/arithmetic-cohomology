import RequestProject.Parshin.PrymKernelComparison.Ledger

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymKernelComparison

/-- Exact logarithmic parameter conversion for q=-t²/4 in real coordinates. -/
theorem node_log_parameter (t : ℝ) (ht : t ≠ 0) :
    -Real.log |-(t^2)/4| = 2*(-Real.log |t|)+Real.log 4 := by
  rw [abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
    Real.log_div (pow_ne_zero 2 (abs_ne_zero.mpr ht)) (by norm_num),Real.log_pow]
  ring

/-- A bounded-remainder version of the proposed δ/6 cancellation. Both
analytic estimates remain explicit inputs, not an invocation of Faltings. -/
theorem delta_sixth_bounded_remainder (L logNorm delta Cn Cd : ℝ)
    (hn : |logNorm-Real.log L| ≤ Cn)
    (hd : |delta-((22/9)*L-6*Real.log L)| ≤ Cd) :
    |logNorm+delta/6-(11/27)*L| ≤ Cn+Cd/6 := by
  have he : logNorm+delta/6-(11/27)*L =
      (logNorm-Real.log L)+(delta-((22/9)*L-6*Real.log L))/6 := by ring
  rw [he]
  calc
    _ ≤ |logNorm-Real.log L|+|(delta-((22/9)*L-6*Real.log L))/6| := abs_add_le _ _
    _ ≤ Cn+Cd/6 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
      exact add_le_add hn (div_le_div_of_nonneg_right hd (by norm_num))

/-- At δ/12 a half log L remains; ordinary unsquared conventions matter. -/
theorem delta_twelfth_bounded_remainder (L logNorm delta Cn Cd : ℝ)
    (hn : |logNorm-Real.log L| ≤ Cn)
    (hd : |delta-((22/9)*L-6*Real.log L)| ≤ Cd) :
    |logNorm+delta/12-(11/54)*L-(1/2)*Real.log L| ≤ Cn+Cd/12 := by
  have he : logNorm+delta/12-(11/54)*L-(1/2)*Real.log L =
      (logNorm-Real.log L)+(delta-((22/9)*L-6*Real.log L))/12 := by ring
  rw [he]
  calc
    _ ≤ |logNorm-Real.log L|+|(delta-((22/9)*L-6*Real.log L))/12| := abs_add_le _ _
    _ ≤ Cn+Cd/12 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)]
      exact add_le_add hn (div_le_div_of_nonneg_right hd (by norm_num))

end ArithCoh.Parshin.PrymKernelComparison
