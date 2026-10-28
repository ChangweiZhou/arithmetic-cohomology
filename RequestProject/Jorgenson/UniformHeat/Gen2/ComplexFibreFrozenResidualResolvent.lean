module

public import RequestProject.Archimedean.ComplexFibreFrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSchur
public import RequestProject.Archimedean.FiniteChartSchurSlice
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The actual residual resolvent on the original finite chart product. Its
scalar entries are the literal convergent Volterra series of the constructed
residual kernel. Constants and the nonzero time interval come from the actual
metric and partition envelopes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenResidualResolventPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance frozenResidualResolventIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P A H

local notation "b" => ED.b

theorem complexFibreFrozenResidualResolventTime_pos :
    0 < complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED := by
  have hb := ED.b_pos
  unfold complexFibreFrozenResidualResolventTime
  positivity

end ArithCoh.Archimedean.UHG.L