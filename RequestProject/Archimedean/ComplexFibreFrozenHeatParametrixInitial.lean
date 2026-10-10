module

public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrix
public import RequestProject.Archimedean.ChartSourceFrozenStrongInitial

/-! Genuine strong initial limits: the diagonal array tends to ψ³, the
transported full array tends to P M, and the original parametrix tends to
the identity by the proved M C=C and R C=id relations. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenHeatParametrixInitialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

theorem tendsto_complexFibreFrozenChartDiagonal (u : P.frames → ChartL2) :
    Tendsto (fun t => complexFibreFrozenChartDiagonal C σ hSmooth L P A t u)
      (𝓝[>] 0) (𝓝 (complexFibreFrozenChartMultiplier C σ hSmooth L P u)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_chartSourceFrozenOperatorTotal (A.weight j.val) (A.smooth j.val) (A.positive j.val)
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j) (u j)

variable (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem tendsto_complexFibreFrozenHeatParametrix
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    Tendsto (fun t => complexFibreFrozenHeatParametrix C σ hSmooth L P A H t f)
      (𝓝[>] 0) (𝓝 f) := by
  have h := (complexFibreFiniteChartSynthesis C σ hSmooth L P A H).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenChartDiagonal C σ hSmooth L P A
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f))
  rw [complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFiniteChartSynthesis_coordinates] at h
  exact h

theorem tendsto_complexFibreFrozenChartKernelOperator (u : P.frames → ChartL2) :
    Tendsto (fun t => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t u)
      (𝓝[>] 0) (𝓝 (complexFibreFrozenChartProjection C σ hSmooth L P A H
        (complexFibreFrozenChartMultiplier C σ hSmooth L P u))) := by
  exact (complexFibreFrozenChartProjection C σ hSmooth L P A H).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenChartDiagonal C σ hSmooth L P A u)

theorem tendsto_complexFibreFrozenChartKernelOperator_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    Tendsto (fun t => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H t
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f))
      (𝓝[>] 0) (𝓝 (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f)) := by
  have h := tendsto_complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f)
  rwa [complexFibreFrozenChartMultiplier_coordinates,
    complexFibreFrozenChartProjection_coordinates] at h

end ArithCoh.Archimedean
