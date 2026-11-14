module

public import RequestProject.Jorgenson.Degeneration.PlumbingSmoothGraftedLimit
public import RequestProject.Jorgenson.Degeneration.PlumbingBackgroundMetric

/-! # Actual smooth cusp metrics on the normalization branch disks -/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal

/-- The fixed punctured normalization coordinate disk. -/
def cuspDisk : Opens ℂ :=
  ⟨{z | z ≠ 0 ∧ ‖z‖ < 1}, isOpen_compl_singleton.inter
    (isOpen_lt continuous_norm continuous_const)⟩

theorem cuspDisk_nonempty : Nonempty cuspDisk := by
  refine ⟨⟨(1 / 2 : ℂ), ?_⟩⟩
  constructor <;> norm_num

/-- Smoothness is proved for the actual grafted cusp density on its punctured domain. -/
theorem graftedCuspDensity_smooth (A : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A (Metric.ball 0 1)) :
    ContDiffOn ℝ ∞ (graftedCuspDensity A) cuspDisk := by
  intro z hz
  have ha := hA.contDiffAt (Metric.isOpen_ball.mem_nhds (by
    simpa [Metric.mem_ball, dist_zero_right] using hz.2))
  have h := (regularGraftedDensity_joint_contDiffAt A hz.1 hz.2 ha).comp z
    (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [Function.comp_def, regularGraftedDensity_zero] using h.contDiffWithinAt

/-- The metric on an actual normalization cusp disk uses the SAME original background chart weight. -/
def branchCuspMetric {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] (e : BaseMetricIndex X)
    (hdisk : Metric.closedBall (0 : ℂ) 1 ⊆ e.val.target)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    AtlasMetric (fun _ : Unit => cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty) := by
  apply oneChartMetric _ rfl (graftedCuspDensity (A.weight e))
  · simpa only [Opens.openPartialHomeomorphSubtypeCoe_target] using
      graftedCuspDensity_smooth (A.weight e)
        ((A.smooth e).mono (Metric.ball_subset_closedBall.trans hdisk))
  · intro z hz
    rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hz
    apply graftedCuspDensity_pos _ hz.1 hz.2
    apply A.positive e z (hdisk ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.le

/-- The inner branch metric is literally the hyperbolic cusp metric. -/
theorem graftedCuspDensity_inner (A : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0)
    (hr : ‖z‖ ≤ (1 / 4 : ℝ)) : graftedCuspDensity A z = cuspDensity z := by
  simp only [graftedCuspDensity, endCutoff_log_zero (norm_pos_iff.mpr hz) hr,
    sub_zero, one_mul, zero_mul, add_zero]

/-- The outer branch metric matches the SAME original background, for gluing on the normalization. -/
theorem graftedCuspDensity_outer (A : ℂ → ℝ) {z : ℂ}
    (hr : (1 / 2 : ℝ) ≤ ‖z‖) : graftedCuspDensity A z = A z := by
  simp only [graftedCuspDensity, endCutoff_log_one hr, sub_self, zero_mul, one_mul, zero_add]

end ArithCoh.Jorgenson.Degeneration.Plumbing
