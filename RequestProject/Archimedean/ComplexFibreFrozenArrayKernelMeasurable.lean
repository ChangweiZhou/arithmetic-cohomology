module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayKernel
public import RequestProject.Archimedean.ComplexFibreChartKernelTransportContinuity
public import RequestProject.Archimedean.ChartSourceFrozenHeatKernelContinuity

/-! Actual finite-array entries are jointly continuous at positive time
and globally measurable. Compact support and genuine overlap continuity
suffice; total chart maps are never assumed globally measurable. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenArrayMeasurablePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem continuousOn_complexFibreFrozenLocalPlaneKernel (j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) := by
  have hc := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_chartSourceFrozenHeatKernel (A.weight j.val) (A.smooth j.val)
      (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
      (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
  apply hc.congr
  intro p hp
  have ht : 0 < p.1 := hp.1
  simp only [complexFibreFrozenLocalPlaneKernel, Function.comp_apply, if_pos ht]

theorem continuousOn_complexFibreFrozenResidualLocalPlaneKernel (j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_chartCompactResidualKernel (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) _ _

theorem continuousOn_complexFibreFrozenChartKernel (i j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenChartKernel C σ hSmooth L P A i j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_complexFibreChartKernelTransport C σ hSmooth L P i j (Ioi 0) isOpen_Ioi
    (complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j)
    (continuousOn_complexFibreFrozenLocalPlaneKernel C σ hSmooth L P A j)
    (fun t x hx y => complexFibreFrozenLocalPlaneKernel_target_zero C σ hSmooth L P A j t hx y)

theorem continuousOn_complexFibreFrozenResidualChartKernel (i j : P.frames) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ univ) :=
  continuousOn_complexFibreChartKernelTransport C σ hSmooth L P i j (Ioi 0) isOpen_Ioi
    (complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j)
    (continuousOn_complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P A H j)
    (fun t x hx y => complexFibreFrozenResidualLocalPlaneKernel_target_zero C σ hSmooth L P A H j t hx y)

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
      complexFibreFrozenChartKernel C σ hSmooth L P A i j p.1 p.2.1 p.2.2) := by
  apply measurable_of_positiveTime_continuous_zero
    (continuousOn_complexFibreFrozenChartKernel C σ hSmooth L P A i j)
  intro t ht x y
  simp only [complexFibreFrozenChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenLocalPlaneKernel, if_neg (not_lt.mpr ht), mul_zero, ite_self]

theorem measurable_complexFibreFrozenResidualChartKernel (i j : P.frames) :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j p.1 p.2.1 p.2.2) := by
  apply measurable_of_positiveTime_continuous_zero
    (continuousOn_complexFibreFrozenResidualChartKernel C σ hSmooth L P A H i j)
  intro t ht x y
  simp only [complexFibreFrozenResidualChartKernel, complexFibreChartKernelTransport,
    complexFibreFrozenResidualLocalPlaneKernel, chartCompactResidualKernel,
    if_neg (not_lt.mpr ht), mul_zero, ite_self]

end ArithCoh.Archimedean
