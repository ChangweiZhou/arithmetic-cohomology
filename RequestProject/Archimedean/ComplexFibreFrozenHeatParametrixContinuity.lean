module

public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrix
public import RequestProject.Archimedean.ChartSourceFrozenL2Continuity

/-! Positive-time strong continuity of the actual finite source-frozen
parametrix on the original integrated Hilbert space and chart array. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenHeatParametrixContinuityPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

theorem complexFibreFrozenChartDiagonal_continuousAt (u : P.frames → ChartL2)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenChartDiagonal C σ hSmooth L P A s u) t := by
  apply continuousAt_pi.mpr
  intro j
  exact chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j) (u j) ht

variable (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreFrozenHeatParametrix_continuousAt
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenHeatParametrix C σ hSmooth L P A H s f) t :=
  (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.continuousAt.comp
    (complexFibreFrozenChartDiagonal_continuousAt C σ hSmooth L P A
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) ht)

theorem complexFibreFrozenChartKernelOperator_continuousAt (u : P.frames → ChartL2)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H s u) t :=
  (complexFibreFrozenChartProjection C σ hSmooth L P A H).continuous.continuousAt.comp
    (complexFibreFrozenChartDiagonal_continuousAt C σ hSmooth L P A u ht)

theorem complexFibreFrozenHeatParametrix_aestronglyMeasurable
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) (T : ℝ) :
    AEStronglyMeasurable (fun t => complexFibreFrozenHeatParametrix C σ hSmooth L P A H t f)
      (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => complexFibreFrozenHeatParametrix C σ hSmooth L P A H t f) (Ioo 0 T) :=
    fun t ht => (complexFibreFrozenHeatParametrix_continuousAt C σ hSmooth L P A H f ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

end ArithCoh.Archimedean
