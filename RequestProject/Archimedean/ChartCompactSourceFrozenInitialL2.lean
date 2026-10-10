module

public import RequestProject.Archimedean.ChartSourceFrozenHeatInitialL2
public import RequestProject.Archimedean.ChartCompactSourceFrozenInitial

/-! The actual chart kernel, with two genuine compact cutoffs, converges to
its initial section in the plane L2 norm. All metric and section bounds are
constructed from the original smooth chart data. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem tendsto_chartCompactSourceFrozenHeat_initial_L2 {Ω : Opens ℂ}
    {A : ℂ → ℝ} {f : ℂ → ℂ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hf : ContDiffOn ℝ ∞ f Ω)
    (ψ χ : 𝓓(Ω, ℂ)) :
    Tendsto (fun t : ℝ => ∫ x : ℂ,
      ‖ψ x * ((∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
        (χ y * f y)) - χ x * f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨F, hFd, hF, hFnear, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos χ.hasCompactSupport
      χ.tsupport_subset
  let g : ℂ → ℂ := fun y => χ y * f y
  have hgd : ContDiff ℝ ∞ g := chartCutoffSection_contDiff χ hf
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hgd.continuous
  have hbound : ∀ y, ‖g y‖ ≤ max B 0 := fun y => (hB y).trans (le_max_left B 0)
  have hinit := tendsto_chartSourceFrozenHeat_initial_L2 ψ hα
    (le_max_right B 0) (fun y => (hb y).1) (fun y => (hb y).2)
    hbound hFd.continuous.measurable hgd.continuous.measurable
    (fun _ _ => hFd.continuous.continuousAt)
    (fun _ _ => hgd.continuous.continuousAt)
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
