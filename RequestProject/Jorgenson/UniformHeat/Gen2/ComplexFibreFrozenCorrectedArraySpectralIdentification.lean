module

public import RequestProject.Archimedean.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedRange
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeatUniqueness
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! Identify the actual corrected array on every array input by the genuine
original weak uniqueness theorem. Its received initial value is R M u.
The proved left projection range then gives C Heat(t) R M, without a right
range or orthogonality assumption. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedArraySpectralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "C₀" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Proj" => complexFibreFrozenChartProjection C σ hSmooth L P A H
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED
local notation "GK" => complexFibreFrozenCorrectedReceivedArrayGraph C σ hSmooth L P A H ED
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "ds" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

theorem complexFibreFrozenCorrectedArray_eq_integratedHeat_comp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Q t - Correction t = (C₀).comp ((Heat t).comp ((R).comp M)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact complexFibreFrozenCorrectedArray_eq_integratedHeat C σ hSmooth L P A H ED ht htτ u

end ArithCoh.Archimedean.UHG.L