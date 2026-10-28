module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedArraySemigroup
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSemigroup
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
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! Transfer the actual corrected-array factorization and restricted-time
semigroup law to its genuine counted-plane Schur operator. The assemble
and slice maps are inverse on their actual L2 carriers. No replacement
Hilbert structure on the finite Pi array is introduced. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedCountedSemigroupPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedCountedSemigroupIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "C₀" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "Correction" => complexFibreFrozenVolterraCorrectionArray C σ hSmooth L P A H ED
local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

theorem complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (S t ht htτ).operator =
      ((U).comp C₀).comp ((Heat t).comp (((R).comp M).comp V)) := by
  rw [complexFibreFrozenCorrectedCountedSchur_eq_array_comp C σ hSmooth L P A H ED ht htτ,
    complexFibreFrozenCorrectedArray_eq_integratedHeat_comp C σ hSmooth L P A H ED ht htτ]
  apply ContinuousLinearMap.ext
  intro f
  rfl

end ArithCoh.Archimedean.UHG.L