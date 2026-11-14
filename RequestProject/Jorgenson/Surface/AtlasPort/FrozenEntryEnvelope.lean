module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayKernelMeasurable
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransportEnvelope
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelBound
public import RequestProject.Archimedean.HeatKernelEnvelopeMono

/-! Every finite-chart entry envelope is derived from the original
partition, smooth positive metrics, genuine cutoffs and overlap Jacobian.
These are the actual geometric inputs to the counted Volterra calculus. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreFrozenLocalPlaneKernel_gaussian_bound (j : P.frames) :
    ∃ B > 0, ∃ c > 0, ∀ t > 0, ∀ x y,
      ‖complexFibreFrozenLocalPlaneKernel 𝔛 P A j t x y‖ ≤
        B * chartFrozenHeatGaussian c t (x - y) := by
  let ψ := complexFibrePartitionTargetCutoff 𝔛 P j
  have hψ (x : ℂ) : ‖ψ x‖ ≤ 1 := complexFibrePartitionTargetCutoff_norm_le 𝔛 P j x
  have hsq (x : ℂ) : ‖chartRealCutoffSquare ψ x‖ ≤ 1 := by
    rw [chartRealCutoffSquare_apply, norm_mul]
    exact (mul_le_mul (hψ x) (hψ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨B, hB, c, hc, hb⟩ := exists_chartSourceFrozenHeatKernel_gaussian_bound
    (A.weight j.val) (A.smooth j.val) (A.positive j.val) (chartRealCutoffSquare ψ) ψ hsq hψ
  refine ⟨B, hB, c, hc, ?_⟩
  intro t ht x y
  simpa only [complexFibreFrozenLocalPlaneKernel, if_pos ht] using hb t ht x y

include H in
theorem exists_complexFibreFrozenChartEntry_envelope (i j : P.frames) :
    ∃ B > 0, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenChartKernel 𝔛 P A i j) (fun _ => B) 1 := by
  obtain ⟨B, hB, c, hc, hb⟩ := complexFibreFrozenLocalPlaneKernel_gaussian_bound 𝔛 P A j
  obtain ⟨D, hD, he⟩ := exists_complexFibreChartKernelTransport_envelope 𝔛 P i j (T₀ := 1)
    (complexFibreFrozenLocalPlaneKernel 𝔛 P A j) (fun _ => B) hc
    (fun _ _ _ => hB.le)
    (fun t x hx y => complexFibreFrozenLocalPlaneKernel_target_zero 𝔛 P A j t hx y)
    (fun t ht _ x y => hb t ht x y)
    (measurable_complexFibreFrozenChartKernel 𝔛 P A i j)
  exact ⟨D * B, mul_pos hD hB, he⟩

theorem exists_complexFibreFrozenResidualChartEntry_envelope (i j : P.frames) :
    ∃ B > 0, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenResidualChartKernel 𝔛 P A H i j)
      (fun t => B / Real.sqrt t) 1 := by
  obtain ⟨B, hB, c, hc, hb⟩ :=
    complexFibreFrozenResidualLocalPlaneKernel_gaussian_bound 𝔛 P A H j
  obtain ⟨D, hD, he⟩ := exists_complexFibreChartKernelTransport_envelope 𝔛 P i j (T₀ := 1)
    (complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j)
    (fun t => B * (1 + 1 / Real.sqrt t)) hc
    (fun t _ _ => mul_nonneg hB.le (by positivity))
    (fun t x hx y => complexFibreFrozenResidualLocalPlaneKernel_target_zero 𝔛 P A H j t hx y)
    (fun t ht _ x y => hb t ht x y)
    (measurable_complexFibreFrozenResidualChartKernel 𝔛 P A H i j)
  refine ⟨2 * D * B, by positivity, ?_⟩
  apply measureHeatKernelEnvelope_mono_profile volume he
  intro t ht ht1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).2 (by simpa using hs1)
  calc
    D * (B * (1 + 1 / Real.sqrt t)) ≤ D * (B * (1 / Real.sqrt t + 1 / Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hB.le) hD.le
    _ = _ := by ring

end ArithCoh.Archimedean.AtlasPort