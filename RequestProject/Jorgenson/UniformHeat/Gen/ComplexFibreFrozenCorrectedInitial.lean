module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Archimedean.ComplexFibreFrozenHeatParametrixInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection

/-! The actual original corrected operator has the genuine strong initial
value. Its correction tends to zero in operator norm after the original
analysis and synthesis maps; no heat equation or domain identification is
used in this initial-value statement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenCorrectedInitialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "J" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "Q₀" => complexFibreFrozenHeatParametrix C σ hSmooth L P A H
local notation "T₀" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED

theorem tendsto_complexFibreFrozenCorrectedOperator_sub_parametrix_zero :
    Tendsto (fun t => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t - Q₀ t)
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) =>
      -((complexFibreFiniteChartSynthesis C σ hSmooth L P A H).comp
        (T.comp (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)))) :=
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).neg
  have hz := (hc.tendsto (0 : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2))).comp
    (tendsto_complexFibreFrozenVolterraCorrectionArray_zero C σ hSmooth L P A H ED)
  have he (t : ℝ) :
      complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t - Q₀ t =
        -((R).comp ((T₀ t).comp J)) := by
    unfold complexFibreFrozenCorrectedOperator
    abel
  simpa only [he, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, neg_zero] using hz

theorem tendsto_complexFibreFrozenCorrectedOperator
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    Tendsto (fun t => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t f)
      (𝓝[>] 0) (𝓝 f) := by
  have hev : Continuous (fun T : ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A H => T f) :=
    continuous_id.clm_apply continuous_const
  have hz : Tendsto
      (fun t => (complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t - Q₀ t) f)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (hev.tendsto (0 : ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ]
        ComplexFibreLineL2 C σ hSmooth L P A H)).comp
      (tendsto_complexFibreFrozenCorrectedOperator_sub_parametrix_zero C σ hSmooth L P A H ED)
    have hz₀ : Tendsto
        (fun t => (complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED t - Q₀ t) f)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [ContinuousLinearMap.zero_apply] using h
    exact hz₀.mono_left nhdsWithin_le_nhds
  have h := hz.add (tendsto_complexFibreFrozenHeatParametrix C σ hSmooth L P A H f)
  simpa only [ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using h

end ArithCoh.Archimedean.UHG