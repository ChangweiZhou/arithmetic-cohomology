module

public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeatUniqueness
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! Apply genuine original spectral uniqueness to the constructed corrected
trajectory, its actual original graph derivative and its derived smooth-test
equation. The initial value is explicitly assigned at zero. This source and
its new domain/weak-equation producers require fresh Lean validation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.UHG

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenSpectralIdentificationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "K₀" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED
local notation "dK" => complexFibreFrozenCorrectedOriginalDerivative C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

theorem complexFibreFrozenCorrectedTrajectory_eq_integratedHeat
    (u : X) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (if t = 0 then u else K₀ t u) = complexFibreIntegratedHeatReal C σ hSmooth L P A H t u := by
  have h := complexFibreIntegratedHeatReal_unique_of_integrated_smooth_tests C σ hSmooth L P A H
    (fun s : ℝ => if s = 0 then u else K₀ s u) (fun s => dK s u)
    (complexFibreFrozenCorrectedTrajectory_continuousOn C σ hSmooth L P A H ED u)
    (fun s hs => by
      simpa only [if_neg (ne_of_gt hs.1)] using
        complexFibreFrozenCorrected_mem_originalGraph C σ hSmooth L P A H ED hs.1 hs.2 u)
    (fun s hs => complexFibreFrozenCorrectedOriginalDerivative_intervalIntegrable C σ hSmooth L P A H ED u hs.1 hs.2)
    (fun s hs v => by
      simpa only [if_pos rfl] using
        complexFibreFrozenCorrectedTrajectory_integrated_smooth_test C σ hSmooth L P A H ED v u hs)
    ht
  simpa only [if_pos rfl] using h

theorem complexFibreFrozenCorrectedOperator_eq_integratedHeat
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    K₀ t u = complexFibreIntegratedHeatReal C σ hSmooth L P A H t u := by
  simpa only [if_neg (ne_of_gt ht)] using
    complexFibreFrozenCorrectedTrajectory_eq_integratedHeat C σ hSmooth L P A H ED u ⟨ht.le, htτ⟩

end ArithCoh.Archimedean.UHG