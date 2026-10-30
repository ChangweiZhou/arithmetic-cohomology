module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusModes
public import Mathlib.Topology.MetricSpace.Bounded

/-! Global smooth zero extension of actual annulus modes. Compact radial
profiles produce genuine globally smooth compact coefficients on the plane;
the zero value at the missing annulus origin is constructed explicitly. -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

def regularAnnulusMode (n : ℤ) (v : ℝ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 0 else annulusModeCoefficient n v z

theorem regularAnnulusMode_eq (n : ℤ) (v : ℝ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularAnnulusMode n v z = annulusModeCoefficient n v z := by
  classical
  exact if_neg hz

theorem regularAnnulusMode_zero (n : ℤ) (v : ℝ → ℂ) : regularAnnulusMode n v 0 = 0 := by
  classical
  exact if_pos rfl

theorem regularAnnulusMode_profile_zero (n : ℤ) (v : ℝ → ℂ) (z : ℂ)
    (hv : v (Real.log ‖z‖) = 0) : regularAnnulusMode n v z = 0 := by
  classical
  by_cases hz : z = 0
  · subst z; exact regularAnnulusMode_zero n v
  · rw [regularAnnulusMode_eq n v hz,annulusModeCoefficient,hv,mul_zero]

theorem regularAnnulusMode_logPullback (n : ℤ) (v : ℝ → ℂ) (w : ℂ) :
    logCoefficient (regularAnnulusMode n v) w = complexModeCoefficient n v w := by
  change regularAnnulusMode n v (Complex.exp w) * logHalfFrame w = _
  rw [regularAnnulusMode_eq n v (Complex.exp_ne_zero w)]
  exact annulusModeCoefficient_logPullback n v w

theorem regularAnnulusMode_eventually_zero (n : ℤ) (v : ℝ → ℂ) (a : ℝ)
    (hv : ∀ s < a, v s = 0) : regularAnnulusMode n v =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos a)] with z hz
  by_cases h0 : z = 0
  · subst z; exact regularAnnulusMode_zero n v
  · have hn : ‖z‖ < Real.exp a := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact regularAnnulusMode_profile_zero n v z
      (hv _ ((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)).mpr hn))

theorem regularAnnulusMode_smooth_of_lower_zero (n : ℤ) (v : ℝ → ℂ)
    (hv : ContDiff ℝ ∞ v) (a : ℝ) (ha : ∀ s < a, v s = 0) :
    ContDiff ℝ ∞ (regularAnnulusMode n v) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (regularAnnulusMode_eventually_zero n v a ha)
  · have hh : {w : ℂ | w ≠ 0} ∈ 𝓝 z :=
      isOpen_ne.mem_nhds hz
    apply ((annulusModeCoefficient_smooth n v hv).contDiffAt hh).congr_of_eventuallyEq
    filter_upwards [hh] with w hw
    exact regularAnnulusMode_eq n v hw

theorem compactProfile_lower_zero (v : ℝ → ℂ) (hv : HasCompactSupport v) :
    ∃ a : ℝ, ∀ s < a, v s = 0 := by
  obtain ⟨r,hr⟩ := hv.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨-|r|-1,?_⟩
  intro s hs
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hb : |s| ≤ r := by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hr h
  nlinarith [neg_le_abs s,le_abs_self r]

theorem regularAnnulusMode_smooth (n : ℤ) (v : ℝ → ℂ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) : ContDiff ℝ ∞ (regularAnnulusMode n v) := by
  obtain ⟨a,ha⟩ := compactProfile_lower_zero v hc
  exact regularAnnulusMode_smooth_of_lower_zero n v hv a ha

theorem regularAnnulusMode_hasCompactSupport (n : ℤ) (v : ℝ → ℂ) (hv : HasCompactSupport v) :
    HasCompactSupport (regularAnnulusMode n v) := by
  obtain ⟨r,hr⟩ := hv.isBounded.subset_closedBall (0 : ℝ)
  have hs : Function.support (regularAnnulusMode n v) ⊆ Metric.closedBall (0 : ℂ) (Real.exp r) := by
    intro z hz
    have h0 : z ≠ 0 := by intro h; subst z; exact hz (regularAnnulusMode_zero n v)
    have hp : v (Real.log ‖z‖) ≠ 0 := fun h => hz (regularAnnulusMode_profile_zero n v z h)
    have hb : |Real.log ‖z‖| ≤ r := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hr (subset_tsupport _ hp)
    have hl : Real.log ‖z‖ ≤ r := (le_abs_self _).trans hb
    have hn : ‖z‖ ≤ Real.exp r := (Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)).mp hl
    simpa only [Metric.mem_closedBall,dist_zero_right] using hn
  exact (isCompact_closedBall (0 : ℂ) (Real.exp r)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal hs Metric.isClosed_closedBall)

end ArithCoh.Jorgenson.Degeneration.Spin
