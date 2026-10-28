module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenArrayEnvelope
public import RequestProject.Archimedean.HeatKernelResidualSchur
public import RequestProject.Archimedean.FiniteChartSchurSlice
public import RequestProject.Archimedean.HeatKernelResidualSeriesEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent

/-! The actual residual resolvent on the original finite chart product. Its
scalar entries are the literal convergent Volterra series of the constructed
residual kernel. Constants and the nonzero time interval come from the actual
metric and partition envelopes. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance frozenResidualResolventIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => complexFibreFrozenResidualCountedChartKernel 𝔛 P A H

local notation "b" => ED.b

theorem complexFibreFrozenResidualResolventTime_pos :
    0 < complexFibreFrozenResidualResolventTime 𝔛 P A H ED := by
  have hb := ED.b_pos
  unfold complexFibreFrozenResidualResolventTime
  positivity

end ArithCoh.Archimedean.AtlasPort.UHG.L