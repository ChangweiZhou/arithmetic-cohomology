import RequestProject.Parshin.IterationFortyOne.TranscendentalBounds
import RequestProject.Parshin.IterationFortyOne.Obstruction

/-! Combined certified benchmark with the remaining analytic and geometric
inputs displayed. This does not construct the arithmetic surface or prove its
Noether formula. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOne

/-- The normalized discriminant of the integer specified in the source. -/
def benchmarkDiscriminant : ℝ := Real.log ((2 : ℝ) ^ 72 * 5 ^ 85) / 40

/-- Full numerical consequence of the explicit Gamma endpoint estimates, the
published height identity, positivity, and the same-model Noether formula. -/
theorem certified_benchmark {h e delta : ℝ}
    (hGamma : GammaEndpointBounds)
    (hHeight : h = Real.log (4 * Real.pi) - (1 / 2) * Real.log gammaProduct)
    (hPositive : 0 ≤ e)
    (hNoether : 12 * h = e + delta - 8 * Real.log (2 * Real.pi)) :
    h < -2597 / 1000 ∧
    delta < -823 / 50 - e ∧
    (∀ A : ℝ, 0 < A →
      ¬(e + 4 * benchmarkDiscriminant ≤
        A * (12 * h - e + 2 * benchmarkDiscriminant))) ∧
    (∀ c₃ : ℝ, e ≤ 3 * delta + 2 * benchmarkDiscriminant + c₃ →
      2001 / 50 + 4 * e < c₃ ∧ 2001 / 50 < c₃) := by
  have hh := height_bound_from_gamma_endpoints hGamma hHeight
  have hd := root_discriminant_bound
  have hdelta := signed_delta_bound hh log_two_pi_bound hNoether
  refine ⟨hh, hdelta, ?_, ?_⟩
  · exact (naive_chern_obstruction hh hd.2 hd.1 hPositive).2.2
  · intro c₃ hc
    exact fixed_coefficients_constant hh log_two_pi_bound hNoether hd.2 hPositive hc

end ArithCoh.Parshin.IterationFortyOne
