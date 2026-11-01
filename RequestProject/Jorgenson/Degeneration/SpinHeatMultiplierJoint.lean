module
public import RequestProject.Jorgenson.Degeneration.SpinHeatMultiplierContinuity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Joint positive-time smoothness of the actual heat multiplier -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem heatResolventMultiplier_joint_contDiffAt {t x : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => heatResolventMultiplier p.1 p.2) (t, x) := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.exp p.1 * expNegInvGlue (p.2 / p.1)) (t,x) :=
    contDiffAt_fst.exp.mul (expNegInvGlue.contDiff.contDiffAt.comp (t,x)
      (contDiffAt_snd.div contDiffAt_fst ht.ne'))
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with p hp
  exact heatResolventMultiplier_eq_glue hp p.2

theorem heatResolventMultiplier_uniform_at {t : ℝ} (ht : 0 < t)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn heatResolventMultiplier (heatResolventMultiplier t) (𝓝 t) K := by
  let D := fun p : ℝ × ℝ => heatResolventMultiplier p.1 p.2
  have hc : ∀ p ∈ ({t} : Set ℝ) ×ˢ K, ContinuousAt D p := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    have hut : u = t := hu
    subst u
    exact (heatResolventMultiplier_joint_contDiffAt (x := x) ht).continuousAt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu := (isCompact_singleton.prod hK).uniformContinuousAt_of_continuousAt D hc
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [Metric.ball_mem_nhds t hδ] with v hv
  intro x hx
  have hd : dist (t,x) (v,x) < δ := by
    simpa [Prod.dist_eq, Metric.mem_ball, dist_comm, hδ] using hv
  exact hh hd ⟨rfl,hx⟩

end ArithCoh.Jorgenson.Degeneration.Spin
