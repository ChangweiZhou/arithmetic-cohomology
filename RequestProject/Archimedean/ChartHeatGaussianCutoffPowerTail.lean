module

public import RequestProject.Archimedean.ChartHeatSecondGaussianTail

/-! Keep the full even power in the genuine off-disk exponential estimate.
This absorbs inverse epsilon factors before weakening the final remainder. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartHeatGaussianCutoffTail_le_even_pow {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (n : ℕ) :
    Real.exp (-(c/2)*(d/ε)^2) ≤
      ((n.factorial : ℝ)/(c*d^2/2)^n)*ε^(2*n) := by
  let a := c*d^2/2
  have ha : 0 < a := by dsimp [a]; positivity
  have h := real_pow_mul_exp_neg_le_factorial_div n ha
    (by positivity : 0 ≤ 1/ε^2)
  have harg : -a*(1/ε^2) = -(c/2)*(d/ε)^2 := by dsimp [a]; ring
  rw [harg] at h
  have hcancel : ε^(2*n)*(1/ε^2)^n = 1 := by
    rw [pow_mul, ← mul_pow]
    simp only [mul_one_div_cancel (pow_ne_zero 2 hε.ne'), one_pow]
  calc
    _ = ε^(2*n)*((1/ε^2)^n*Real.exp (-(c/2)*(d/ε)^2)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ε^(2*n)*((n.factorial : ℝ)/a^n) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hε.le _)
    _ = _ := by dsimp [a]; ring

theorem chartHeatGaussianCutoffTail_le_fourth {c d ε : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) :
    Real.exp (-(c/2)*(d/ε)^2) ≤ (8/(c^2*d^4))*ε^4 := by
  have h := chartHeatGaussianCutoffTail_le_even_pow hc hd hε 2
  norm_num at h
  convert h using 1 <;> field_simp [hc.ne',hd.ne'] <;> ring

end ArithCoh.Archimedean
