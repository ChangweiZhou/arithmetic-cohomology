module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestAdjoint

/-! # Transferring literal profile derivatives across original compact tests -/
@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialSmooth_mul_test_integrable (p : ℝ → ℂ) (hp : Continuous p) (f : RadialTest) :
    Integrable (fun r => p r * f r) :=
  (hp.mul f.contDiff.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left

theorem radialSmooth_test_deriv_pair (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (f : RadialTest) :
    (∫ r, p r * testDeriv f r) = -(∫ r, deriv p r * f r) := by
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun r => ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt)
    (fun r => ((contDiff_infty_iff_deriv.mp f.contDiff).1 r).hasDerivAt)
    (radialSmooth_mul_test_integrable p hp.continuous (testDeriv f))
    (radialSmooth_mul_test_integrable (deriv p) (contDiff_infty_iff_deriv.mp hp).2.continuous f)
    (radialSmooth_mul_test_integrable p hp.continuous f)

theorem radialSmooth_test_second_pair (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (f : RadialTest) :
    (∫ r, deriv (deriv p) r * f r) = ∫ r, p r * testDeriv (testDeriv f) r := by
  rw [radialSmooth_test_deriv_pair p hp (testDeriv f),
    radialSmooth_test_deriv_pair (deriv p) (contDiff_infty_iff_deriv.mp hp).2 f, neg_neg]

theorem radialProfile_reflect_deriv (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (x : ℝ) :
    deriv (fun y => p (x - y)) = fun y => -deriv p (x - y) := by
  funext y
  have hh := (((contDiff_infty_iff_deriv.mp hp).1 (x - y)).hasDerivAt).scomp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  simpa only [zero_sub, one_smul, neg_smul] using hh.deriv

theorem radialProfile_reflect_second (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (x : ℝ) :
    deriv (deriv (fun y => p (x - y))) = fun y => deriv (deriv p) (x - y) := by
  rw [radialProfile_reflect_deriv p hp x]
  have hdp := (contDiff_infty_iff_deriv.mp hp).2
  funext y
  have hh := (((contDiff_infty_iff_deriv.mp hdp).1 (x - y)).hasDerivAt).scomp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  simpa only [zero_sub, neg_smul, one_smul, neg_neg] using hh.neg.deriv


theorem radialProfile_second_test_transfer (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p)
    (x : ℝ) (f : RadialTest) :
    (∫ y, deriv (deriv p) (x - y) * f y) =
      ∫ y, p (x - y) * testDeriv (testDeriv f) y := by
  have hq : ContDiff ℝ ∞ (fun y => p (x - y)) := hp.comp (contDiff_const.sub contDiff_id)
  have hh := radialSmooth_test_second_pair (fun y => p (x - y)) hq f
  rwa [radialProfile_reflect_second p hp x] at hh

end ArithCoh.Jorgenson.Degeneration.Spin
