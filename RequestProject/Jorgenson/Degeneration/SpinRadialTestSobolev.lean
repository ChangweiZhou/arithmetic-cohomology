module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Actual one-dimensional test-function point evaluation from graph energy -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialTest_norm_sq_integral (f : RadialTest) :
    ‖testL2 f‖ ^ 2 = ∫ r, ‖f r‖ ^ 2 := by
  rw [ArithCoh.Archimedean.complexL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [coeFn_testL2 f] with r hr
  rw [hr]

theorem radialTest_point_energy (f : RadialTest) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ ‖testL2 f‖ ^ 2 + ‖testL2 (testDeriv f)‖ ^ 2 := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  let a := min (x - 1) (-R - 1)
  have hax : a ≤ x := (min_le_left _ _).trans (by linarith)
  have hfa : f a = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ha
    have hb := hR a ha
    have hc : -a ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using neg_le_abs a
    have hd : a ≤ -R - 1 := min_le_right _ _
    linarith
  let F := fun r => ‖f r‖ ^ 2
  let P := fun r => 2 * inner ℝ (f r) (testDeriv f r)
  let Q := fun r => ‖f r‖ ^ 2 + ‖testDeriv f r‖ ^ 2
  have hp : Continuous P := continuous_const.mul
    (f.contDiff.continuous.inner (𝕜 := ℝ) (testDeriv f).contDiff.continuous)
  have hq : Continuous Q := (f.contDiff.continuous.norm.pow 2).add
    ((testDeriv f).contDiff.continuous.norm.pow 2)
  have hd (r : ℝ) : HasDerivAt F (P r) r :=
    (((contDiff_infty_iff_deriv.mp f.contDiff).1 r).hasDerivAt).norm_sq
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (hp.intervalIntegrable a x)
  have hpoint (r : ℝ) : P r ≤ Q r := by
    have hh := real_inner_le_norm (f r) (testDeriv f r)
    dsimp only [P,Q]
    nlinarith [sq_nonneg (‖f r‖ - ‖testDeriv f r‖)]
  have hPQ := intervalIntegral.integral_mono_on (μ := volume) hax (hp.intervalIntegrable a x)
    (hq.intervalIntegrable a x) (fun r _ => hpoint r)
  have hi1 : Integrable (fun r => ‖f r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm f.contDiff.continuous.aestronglyMeasurable).mp (test_memLp f)
  have hi2 : Integrable (fun r => ‖testDeriv f r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (testDeriv f).contDiff.continuous.aestronglyMeasurable).mp
      (test_memLp (testDeriv f))
  have hQ : Integrable Q := hi1.add hi2
  have hb := setIntegral_le_integral (s := Ioc a x) hQ
    (Filter.Eventually.of_forall fun r => add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← intervalIntegral.integral_of_le hax] at hb
  have hz : F a = 0 := by simp only [F,hfa,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  calc
    _ ≤ ∫ r in a..x, P r := by rw [he,hz,sub_zero]
    _ ≤ ∫ r in a..x, Q r := hPQ
    _ ≤ ∫ r, Q r := hb
    _ = _ := by rw [integral_add hi1 hi2,← radialTest_norm_sq_integral,← radialTest_norm_sq_integral]

end ArithCoh.Jorgenson.Degeneration.Spin
