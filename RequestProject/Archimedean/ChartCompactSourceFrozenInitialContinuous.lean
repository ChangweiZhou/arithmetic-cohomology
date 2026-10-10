module

public import RequestProject.Archimedean.ChartCompactSourceFrozenInitialL2

/-! Continuous chart representatives suffice for the actual initial limit.
This permits extension to all L2 inputs by the existing bounded-continuous
density theorem and the independently constructed uniform Schur bound. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem chartCutoffSection_continuous {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ))
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) :
    Continuous (fun z => χ z * f z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact χ.contDiff.continuous.continuousAt.mul
      (hf.continuousAt (Ω.isOpen.mem_nhds (χ.tsupport_subset hz)))
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
      change χ w = 0 at hw
      simp only [hw, zero_mul])

theorem tendsto_chartCompactSourceFrozenHeat_initial_L2_continuous {Ω : Opens ℂ}
    {A : ℂ → ℝ} {f : ℂ → ℂ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hf : ContinuousOn f Ω)
    (ψ χ : 𝓓(Ω, ℂ)) :
    Tendsto (fun t : ℝ => ∫ x : ℂ,
      ‖ψ x * ((∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
        (χ y * f y)) - χ x * f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F, hFd, hF, hFnear, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos χ.hasCompactSupport
      χ.tsupport_subset
  let g : ℂ → ℂ := fun y => χ y * f y
  have hgc : Continuous g := chartCutoffSection_continuous χ hf
  have hgs : HasCompactSupport g := χ.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := hgs.exists_bound_of_continuous hgc
  have hbound : ∀ y, ‖g y‖ ≤ max B 0 := fun y => (hB y).trans (le_max_left B 0)
  have hinit := tendsto_chartSourceFrozenHeat_initial_L2 ψ hα
    (le_max_right B 0) (fun y => (hb y).1) (fun y => (hb y).2)
    hbound hFd.continuous.measurable hgc.measurable
    (fun _ _ => hFd.continuous.continuousAt) (fun _ _ => hgc.continuousAt)
  have heq (t : ℝ) (x : ℂ) : (∫ y : ℂ,
      (chartFrozenHeatGaussian (F y) t (x - y) : ℂ) * g y) =
      ∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * (χ y * f y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : χ y = 0
    · simp only [g, hy, zero_mul, mul_zero]
    · rw [hF y (subset_closure (Function.mem_support.mpr hy))]
  simpa only [heq, g] using hinit

end ArithCoh.Archimedean
