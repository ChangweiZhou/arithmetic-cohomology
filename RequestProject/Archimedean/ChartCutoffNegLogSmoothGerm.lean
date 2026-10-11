module

public import RequestProject.Archimedean.ChartCutoffLogResidual
public import RequestProject.Archimedean.ChartSmoothCompactLocalization

/-! The literal compact cutoff negative logarithm is smooth off its pole.
An existing actual compact-localization construction then supplies a genuine
compact chart test with the same germ at each non-pole chart point. -/

@[expose] public noncomputable section

open Set Filter TopologicalSpace Metric
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- This is actual smoothness of the literal logarithmic expression away from its pole. -/
theorem chartCutoffNegLogPotential_contDiffOn_compl_pole
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    ContDiffOn ℝ ∞ (chartCutoffNegLogPotential Ω a ha) ({a}ᶜ : Set ℂ) := by
  intro z hz
  have hza : z ≠ a := hz
  exact (((chartLogCutoff Ω a ha).contDiff.contDiffAt.mul
    (chartLogNormAt_contDiffAt a hza)).neg).contDiffWithinAt

/-- A non-pole germ is realized by an actual smooth compact test in the original target. -/
theorem exists_chartCutoffNegLogPotential_test_germ
    (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) (z : ℂ) (hz : z ∈ Ω) (hza : z ≠ a) :
    ∃ t : 𝓓(Ω, ℂ), (t : ℂ → ℂ) =ᶠ[𝓝 z] chartCutoffNegLogPotential Ω a ha := by
  let U : Set ℂ := Ω ∩ {a}ᶜ
  have hU : IsOpen U := (Ω).isOpen.inter isClosed_singleton.isOpen_compl
  have hzU : z ∈ U := ⟨hz, hza⟩
  have hF : ContDiffOn ℝ ∞ (chartCutoffNegLogPotential Ω a ha) U :=
    (chartCutoffNegLogPotential_contDiffOn_compl_pole Ω a ha).mono inter_subset_right
  obtain ⟨r, hr, _, g, hg, hgc, hgs, he⟩ :=
    exists_smoothCompactSupport_tsupport_subset_eqOn_ball hU hzU hF
  let t : 𝓓(Ω, ℂ) := ⟨g, hg, hgc, hgs.trans inter_subset_left⟩
  refine ⟨t, ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact he hw

end ArithCoh.Archimedean
