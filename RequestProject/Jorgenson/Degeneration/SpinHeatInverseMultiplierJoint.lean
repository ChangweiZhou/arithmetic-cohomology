module
public import RequestProject.Jorgenson.Degeneration.SpinHeatGeneratorMultiplier

/-! # Joint positive-time smoothness of the actual generator multiplier -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem heatInverseResolventMultiplier_joint_contDiffAt {t x : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => heatInverseResolventMultiplier p.1 p.2) (t,x) := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ => y⁻¹ * expNegInvGlue y) := by
    simpa only [Polynomial.eval_X] using
      (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X)
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      (Real.exp p.1 / p.1) * ((p.2 / p.1)⁻¹ * expNegInvGlue (p.2 / p.1))) (t,x) :=
    (contDiffAt_fst.exp.div contDiffAt_fst ht.ne').mul
      (hc.contDiffAt.comp (t,x) (contDiffAt_snd.div contDiffAt_fst ht.ne'))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with p hp
  exact heatInverseResolventMultiplier_glue hp p.2

end ArithCoh.Jorgenson.Degeneration.Spin
