module

public import RequestProject.Archimedean.ChartSourceFrozenHeatInitialScaling
public import RequestProject.Archimedean.ChartCompactPositiveMetricExtension

/-! The actual compact-source chart kernel tends to its initial data. The
metric extension and all domination constants are constructed from smooth
positive chart coefficients and the genuine compact support. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem chartCutoffSection_contDiff {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ))
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiff ℝ ∞ (fun z => χ z * f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · exact χ.contDiff.contDiffAt.mul
      (hf.contDiffAt (Ω.isOpen.mem_nhds (χ.tsupport_subset hz)))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
      change χ w = 0 at hw
      simp only [hw, zero_mul])

theorem tendsto_chartCompactSourceFrozenHeat_initial {Ω : Opens ℂ}
    {A : ℂ → ℝ} {f : ℂ → ℂ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hf : ContDiffOn ℝ ∞ f Ω)
    (χ : 𝓓(Ω, ℂ)) {x : ℂ} (hx : x ∈ Ω) :
    Tendsto (fun t : ℝ => ∫ y : ℂ,
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * (χ y * f y))
      (𝓝[>] 0) (𝓝 (χ x * f x)) := by
  let S : Set ℂ := insert x (tsupport χ)
  have hS : IsCompact S := χ.hasCompactSupport.insert x
  have hsub : S ⊆ Ω := by
    intro y hy
    rcases hy with rfl | hy
    · exact hx
    · exact χ.tsupport_subset hy
  obtain ⟨F, hFd, hF, hFnear, α, hα, β, hb⟩ :=
    exists_chartCompactPositiveMetricExtension hA hApos hS hsub
  let g : ℂ → ℂ := fun y => χ y * f y
  have hgd : ContDiff ℝ ∞ g := chartCutoffSection_contDiff χ hf
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hgd.continuous
  have hbound : ∀ y, ‖g y‖ ≤ max B 0 := fun y => (hB y).trans (le_max_left B 0)
  have hinit := tendsto_chartSourceFrozenHeat_initial_time (x := x) hα
    (le_max_right B 0) (fun y => (hb y).1) (fun y => (hb y).2)
    hbound hFd.continuous.measurable hgd.continuous.measurable
    hFd.continuous.continuousAt hgd.continuous.continuousAt
  have heq (t : ℝ) : (∫ y : ℂ,
      (chartFrozenHeatGaussian (F y) t (x - y) : ℂ) * g y) =
      ∫ y : ℂ, (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) * (χ y * f y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : χ y = 0
    · simp [g, hy]
    · have hys : y ∈ S := Or.inr (subset_closure (Function.mem_support.mpr hy))
      rw [hF y hys]
  simpa only [heq, g] using hinit

end ArithCoh.Archimedean
