import RequestProject.Parshin.IterationFortyOne.Benchmark
import RequestProject.Parshin.IterationFortyOne.GammaIntegralBounds

/-! XLI's numerical obstruction with all elementary Gamma/exp/log analysis
proved. Remaining premises concern the arithmetic curve's geometric invariants. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOne

/-- The numerical benchmark now has no analytic approximation hypothesis.
The height identity, positivity and arithmetic Noether equality remain explicit
geometric inputs, rather than assertions about an unconstructed curve. -/
theorem realized_benchmark {h e delta : ℝ}
    (hHeight : h = Real.log (4 * Real.pi) - (1 / 2) * Real.log gammaProduct)
    (hPositive : 0 ≤ e)
    (hNoether : 12 * h = e + delta - 8 * Real.log (2 * Real.pi)) :
    h < -2597 / 1000 ∧
    delta < -823 / 50 - e ∧
    (∀ A : ℝ, 0 < A →
      ¬(e + 4 * benchmarkDiscriminant ≤
        A * (12 * h - e + 2 * benchmarkDiscriminant))) ∧
    (∀ c₃ : ℝ, e ≤ 3 * delta + 2 * benchmarkDiscriminant + c₃ →
      2001 / 50 + 4 * e < c₃ ∧ 2001 / 50 < c₃) :=
  certified_benchmark gamma_endpoint_bounds hHeight hPositive hNoether

end ArithCoh.Parshin.IterationFortyOne
