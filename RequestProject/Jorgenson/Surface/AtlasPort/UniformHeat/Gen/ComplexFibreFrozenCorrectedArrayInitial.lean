module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! The corrected finite chart array starts at the true projected cutoff
multiplier P M. Its received original-carrier action therefore starts at
R M on every array input. The existing original corrected operator is
recovered on analysis-coordinate inputs; no right-range identity is used. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "J" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "M" => complexFibreFrozenChartMultiplier 𝔛 P
local notation "Proj" => complexFibreFrozenChartProjection 𝔛 P A H
local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED

theorem tendsto_complexFibreFrozenCorrectedArray (u : P.frames → ChartL2) :
    Tendsto (fun t => Q t u - Correction t u) (𝓝[>] 0) (𝓝 (Proj (M u))) := by
  have hev : Continuous (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => T u) :=
    continuous_id.clm_apply continuous_const
  have hz : Tendsto (fun t => Correction t u) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [ContinuousLinearMap.zero_apply] using
      (hev.tendsto (0 : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2))).comp
        (tendsto_complexFibreFrozenVolterraCorrectionArray_zero 𝔛 P A H ED)
  simpa only [sub_zero] using
    (tendsto_complexFibreFrozenChartKernelOperator 𝔛 P A H u).sub
      (hz.mono_left nhdsWithin_le_nhds)

theorem tendsto_complexFibreFrozenCorrectedReceivedArray (u : P.frames → ChartL2) :
    Tendsto (fun t => R (Q t u - Correction t u)) (𝓝[>] 0) (𝓝 (R (M u))) := by
  have h := (R).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenCorrectedArray 𝔛 P A H ED u)
  change Tendsto (fun t => R (Q t u - Correction t u)) (𝓝[>] 0)
    (𝓝 (R (J (R (M u))))) at h
  rw [complexFibreFiniteChartSynthesis_coordinates] at h
  exact h

end ArithCoh.Archimedean.AtlasPort.UHG