module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenHeatParametrixInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection

/-! The actual original corrected operator has the genuine strong initial
value. Its correction tends to zero in operator norm after the original
analysis and synthesis maps; no heat equation or domain identification is
used in this initial-value statement. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "J" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix 𝔛 P A H
local notation "T₀" => complexFibreFrozenVolterraCorrectionArray 𝔛 P A H ED

theorem tendsto_complexFibreFrozenCorrectedOperator_sub_parametrix_zero :
    Tendsto (fun t => complexFibreFrozenCorrectedOperator 𝔛 P A H ED t - Q₀ t)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) =>
      -((complexFibreFiniteChartSynthesis 𝔛 P A H).comp
        (T.comp (complexFibreLineL2FiniteCoordinates 𝔛 P A H)))) :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).neg
  have hz := (hc.tendsto (0 : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2))).comp
    (tendsto_complexFibreFrozenVolterraCorrectionArray_zero 𝔛 P A H ED)
  have he (t : ℝ) :
      complexFibreFrozenCorrectedOperator 𝔛 P A H ED t - Q₀ t =
        -((R).comp ((T₀ t).comp J)) := by
    unfold complexFibreFrozenCorrectedOperator
    abel
  simpa only [he, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, neg_zero] using hz

theorem tendsto_complexFibreFrozenCorrectedOperator
    (f : ComplexFibreLineL2 𝔛 P A H) :
    Tendsto (fun t => complexFibreFrozenCorrectedOperator 𝔛 P A H ED t f)
      (𝓝[>] 0) (𝓝 f) := by
  have hev : Continuous (fun T : ComplexFibreLineL2 𝔛 P A H →L[ℂ]
      ComplexFibreLineL2 𝔛 P A H => T f) :=
    continuous_id.clm_apply continuous_const
  have hz : Tendsto
      (fun t => (complexFibreFrozenCorrectedOperator 𝔛 P A H ED t - Q₀ t) f)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (hev.tendsto (0 : ComplexFibreLineL2 𝔛 P A H →L[ℂ]
        ComplexFibreLineL2 𝔛 P A H)).comp
      (tendsto_complexFibreFrozenCorrectedOperator_sub_parametrix_zero 𝔛 P A H ED)
    have hz₀ : Tendsto
        (fun t => (complexFibreFrozenCorrectedOperator 𝔛 P A H ED t - Q₀ t) f)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [ContinuousLinearMap.zero_apply] using h
    exact hz₀.mono_left nhdsWithin_le_nhds
  have h := hz.add (tendsto_complexFibreFrozenHeatParametrix 𝔛 P A H f)
  simpa only [ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using h

end ArithCoh.Archimedean.AtlasPort.UHG