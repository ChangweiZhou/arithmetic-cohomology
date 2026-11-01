module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! The corrected finite chart array starts at the true projected cutoff
multiplier P M. Its received original-carrier action therefore starts at
R M on every array input. The existing original corrected operator is
recovered on analysis-coordinate inputs; no right-range identity is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedArrayInitialPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "J" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Proj" => complexFibreFrozenChartProjection C σ hSmooth L P A H
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED

theorem tendsto_complexFibreFrozenCorrectedArray (u : P.frames → ChartL2) :
    Tendsto (fun t => Q t u - Correction t u) (𝓝[>] 0) (𝓝 (Proj (M u))) := by
  have hev : Continuous (fun T : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) => T u) :=
    continuous_id.clm_apply continuous_const
  have hz : Tendsto (fun t => Correction t u) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [ContinuousLinearMap.zero_apply] using
      (hev.tendsto (0 : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2))).comp
        (tendsto_complexFibreFrozenVolterraCorrectionArray_zero C σ hSmooth L P A H ED)
  simpa only [sub_zero] using
    (tendsto_complexFibreFrozenChartKernelOperator C σ hSmooth L P A H u).sub
      (hz.mono_left nhdsWithin_le_nhds)

theorem tendsto_complexFibreFrozenCorrectedReceivedArray (u : P.frames → ChartL2) :
    Tendsto (fun t => R (Q t u - Correction t u)) (𝓝[>] 0) (𝓝 (R (M u))) := by
  have h := (R).continuous.continuousAt.tendsto.comp
    (tendsto_complexFibreFrozenCorrectedArray C σ hSmooth L P A H ED u)
  change Tendsto (fun t => R (Q t u - Correction t u)) (𝓝[>] 0)
    (𝓝 (R (J (R (M u))))) at h
  rw [complexFibreFiniteChartSynthesis_coordinates] at h
  exact h

end ArithCoh.Archimedean.UHG