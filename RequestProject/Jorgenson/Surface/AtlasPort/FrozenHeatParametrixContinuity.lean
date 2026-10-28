module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrix
public import RequestProject.Archimedean.ChartSourceFrozenL2Continuity

/-! Positive-time strong continuity of the actual finite source-frozen
parametrix on the original integrated Hilbert space and chart array. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)

theorem complexFibreFrozenChartDiagonal_continuousAt (u : P.frames → ChartL2)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenChartDiagonal 𝔛 P A s u) t := by
  apply continuousAt_pi.mpr
  intro j
  exact chartSourceFrozenOperatorTotal_continuousAt (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j) (u j) ht

variable (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreFrozenHeatParametrix_continuousAt
    (f : ComplexFibreLineL2 𝔛 P A H) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenHeatParametrix 𝔛 P A H s f) t :=
  (complexFibreFiniteChartSynthesis 𝔛 P A H).continuous.continuousAt.comp
    (complexFibreFrozenChartDiagonal_continuousAt 𝔛 P A
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) ht)

theorem complexFibreFrozenChartKernelOperator_continuousAt (u : P.frames → ChartL2)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => complexFibreFrozenChartKernelOperator 𝔛 P A H s u) t :=
  (complexFibreFrozenChartProjection 𝔛 P A H).continuous.continuousAt.comp
    (complexFibreFrozenChartDiagonal_continuousAt 𝔛 P A u ht)

theorem complexFibreFrozenHeatParametrix_aestronglyMeasurable
    (f : ComplexFibreLineL2 𝔛 P A H) (T : ℝ) :
    AEStronglyMeasurable (fun t => complexFibreFrozenHeatParametrix 𝔛 P A H t f)
      (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun t => complexFibreFrozenHeatParametrix 𝔛 P A H t f) (Ioo 0 T) :=
    fun t ht => (complexFibreFrozenHeatParametrix_continuousAt 𝔛 P A H f ht.1).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

end ArithCoh.Archimedean.AtlasPort