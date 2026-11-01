module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayKernel
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransportContinuity
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelContinuity

/-! Actual finite-array entries are jointly continuous at positive time
and globally measurable. Compact support and genuine overlap continuity
suffice; total chart maps are never assumed globally measurable. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem continuousOn_complexFibreFrozenLocalPlaneKernel (j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenLocalPlaneKernel 𝔛 P A j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  have hc := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_chartSourceFrozenHeatKernel (A.weight j.val) (A.smooth j.val)
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
      (complexFibrePartitionTargetCutoff 𝔛 P j))
  apply hc.congr
  intro p hp
  have ht : 0 < p.1 := hp.1
  simp only [complexFibreFrozenLocalPlaneKernel, Function.comp_apply, if_pos ht]

theorem continuousOn_complexFibreFrozenResidualLocalPlaneKernel (j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_chartCompactResidualKernel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _

theorem continuousOn_complexFibreFrozenChartKernel (i j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenChartKernel 𝔛 P A i j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_complexFibreChartKernelTransport 𝔛 P i j (Ioi 0) isOpen_Ioi
    (complexFibreFrozenLocalPlaneKernel 𝔛 P A j)
    (continuousOn_complexFibreFrozenLocalPlaneKernel 𝔛 P A j)
    (fun t x hx y => complexFibreFrozenLocalPlaneKernel_target_zero 𝔛 P A j t hx y)

theorem continuousOn_complexFibreFrozenResidualChartKernel (i j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualChartKernel 𝔛 P A H i j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_complexFibreChartKernelTransport 𝔛 P i j (Ioi 0) isOpen_Ioi
    (complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j)
    (continuousOn_complexFibreFrozenResidualLocalPlaneKernel 𝔛 P A H j)
    (fun t x hx y => complexFibreFrozenResidualLocalPlaneKernel_target_zero 𝔛 P A H j t hx y)

private theorem measurable_of_positiveTime_continuous_zero {F : ℝ → ℂ → ℂ → ℂ}
    (hc : ContinuousOn (fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ))
    (hz : ∀ t, t ≤ 0 → ∀ x y, F t x y = 0) :
    Measurable (fun p : ℝ × ℂ × ℂ => F p.1 p.2.1 p.2.2) := by
  have hzero : ContinuousOn (fun _ : ℝ × ℂ × ℂ => (0 : ℂ)) (Ioi 0 ×ˢ univ)ᶜ :=
    continuous_const.continuousOn
  have hm := hc.measurable_piecewise hzero (measurableSet_Ioi.prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases ht : 0 < p.1
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_pos ht]
  · simp only [Set.piecewise, mem_prod, mem_Ioi, mem_univ, and_true, if_neg ht,
      hz p.1 (le_of_not_gt ht) p.2.1 p.2.2]

theorem measurable_complexFibreFrozenChartKernel (i j : P.frames) :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenChartKernel 𝔛 P A i j p.1 p.2.1 p.2.2) := by
  apply measurable_of_positiveTime_continuous_zero
    (continuousOn_complexFibreFrozenChartKernel 𝔛 P A i j)
  intro t ht x y
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenLocalPlaneKernel, if_neg (not_lt.mpr ht), mul_zero, ite_self]

theorem measurable_complexFibreFrozenResidualChartKernel (i j : P.frames) :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualChartKernel 𝔛 P A H i j p.1 p.2.1 p.2.2) := by
  apply measurable_of_positiveTime_continuous_zero
    (continuousOn_complexFibreFrozenResidualChartKernel 𝔛 P A H i j)
  intro t ht x y
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenResidualLocalPlaneKernel, chartCompactResidualKernel,
    if_neg (not_lt.mpr ht), mul_zero, ite_self]

end ArithCoh.Archimedean.AtlasPort