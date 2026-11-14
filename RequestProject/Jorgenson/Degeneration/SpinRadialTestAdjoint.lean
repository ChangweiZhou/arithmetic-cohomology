module

public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The actual radial test derivative is skew adjoint

Integration by parts is on the real line with the original complex Hermitian
pairing and actual compactly supported smooth tests. No boundary behavior or
formal-adjoint identity is assumed.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Conjugate of the original test, with its inherited compact support. -/
def testConj (f : RadialTest) : RadialTest :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap f

theorem test_integrable_conj_mul (f g : RadialTest) :
    Integrable (fun r : ℝ => star (f r) * g r) := by
  exact ((testConj f).contDiff.continuous.mul g.contDiff.continuous).integrable_of_hasCompactSupport
    (testConj f).hasCompactSupport.mul_right

/-- Exact whole-line integration by parts for the literal derivative. -/
theorem test_deriv_pair (f g : RadialTest) :
    (∫ r : ℝ, star (testDeriv f r) * g r) =
      -(∫ r : ℝ, star (f r) * testDeriv g r) := by
  have hf : ∀ r, HasDerivAt (fun r => star (f r)) (star (testDeriv f r)) r :=
    fun r => ((contDiff_infty_iff_deriv.mp f.contDiff).1 r).hasDerivAt.star
  have hg : ∀ r, HasDerivAt g (testDeriv g r) r :=
    fun r => ((contDiff_infty_iff_deriv.mp g.contDiff).1 r).hasDerivAt
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hf hg
    (test_integrable_conj_mul f (testDeriv g))
    (test_integrable_conj_mul (testDeriv f) g) (test_integrable_conj_mul f g)
  exact (neg_eq_iff_eq_neg).mp h.symm

/-- The Hilbert identity comes from the integral pairing of genuine tests. -/
theorem testDeriv_formalAdjoint (f g : RadialTest) :
    ⟪testL2 (testDeriv f), testL2 g⟫_ℂ = -⟪testL2 f, testL2 (testDeriv g)⟫_ℂ := by
  rw [testL2_inner, testL2_inner]
  exact test_deriv_pair f g

end ArithCoh.Jorgenson.Degeneration.Spin
