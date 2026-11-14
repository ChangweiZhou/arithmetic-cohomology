module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrix
public import RequestProject.Archimedean.ChartSourceFrozenStrongInitial

/-! Genuine strong initial limits: the diagonal array tends to ψ³, the
transported full array tends to P M, and the original parametrix tends to
the identity by the proved M C=C and R C=id relations. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)

theorem tendsto_complexFibreFrozenChartDiagonal (u : P.frames → ChartL2) :
    Tendsto (fun t => complexFibreFrozenChartDiagonal 𝔛 P A t u)
      (𝓝[>] 0) (𝓝 (complexFibreFrozenChartMultiplier 𝔛 P u)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j) (u j)

variable (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem tendsto_complexFibreFrozenHeatParametrix
    (f : ComplexFibreLineL2 𝔛 P A H) :
    Tendsto (fun t => complexFibreFrozenHeatParametrix 𝔛 P A H t f)
      (𝓝[>] 0) (𝓝 f) := by
  have h := (complexFibreFiniteChartSynthesis 𝔛 P A H).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenChartDiagonal 𝔛 P A
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f))
  rw [complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFiniteChartSynthesis_coordinates] at h
  exact h

theorem tendsto_complexFibreFrozenChartKernelOperator (u : P.frames → ChartL2) :
    Tendsto (fun t => complexFibreFrozenChartKernelOperator 𝔛 P A H t u)
      (𝓝[>] 0) (𝓝 (complexFibreFrozenChartProjection 𝔛 P A H
        (complexFibreFrozenChartMultiplier 𝔛 P u))) := by
  exact (complexFibreFrozenChartProjection 𝔛 P A H).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenChartDiagonal 𝔛 P A u)

theorem tendsto_complexFibreFrozenChartKernelOperator_coordinates
    (f : ComplexFibreLineL2 𝔛 P A H) :
    Tendsto (fun t => complexFibreFrozenChartKernelOperator 𝔛 P A H t
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f))
      (𝓝[>] 0) (𝓝 (complexFibreLineL2FiniteCoordinates 𝔛 P A H f)) := by
  have h := tendsto_complexFibreFrozenChartKernelOperator 𝔛 P A H
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H f)
  rwa [complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFrozenChartProjection_coordinates] at h

end ArithCoh.Archimedean.AtlasPort