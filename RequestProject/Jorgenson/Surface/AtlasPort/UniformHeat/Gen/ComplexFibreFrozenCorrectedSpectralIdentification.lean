module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedSpectralHeatUniqueness
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! Apply genuine original spectral uniqueness to the constructed corrected
trajectory, its actual original graph derivative and its derived smooth-test
equation. The initial value is explicitly assigned at zero. This source and
its new domain/weak-equation producers require fresh Lean validation. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "K₀" => complexFibreFrozenCorrectedOperator 𝔛 P A H ED
local notation "dK" => complexFibreFrozenCorrectedOriginalDerivative 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED

theorem complexFibreFrozenCorrectedTrajectory_eq_integratedHeat
    (u : X) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (if t = 0 then u else K₀ t u) = complexFibreIntegratedHeatReal 𝔛 P A H t u := by
  have h := complexFibreIntegratedHeatReal_unique_of_integrated_smooth_tests 𝔛 P A H
    (fun s : ℝ => if s = 0 then u else K₀ s u) (fun s => dK s u)
    (complexFibreFrozenCorrectedTrajectory_continuousOn 𝔛 P A H ED u)
    (fun s hs => by
      simpa only [if_neg (ne_of_gt hs.1)] using
        complexFibreFrozenCorrected_mem_originalGraph 𝔛 P A H ED hs.1 hs.2 u)
    (fun s hs => complexFibreFrozenCorrectedOriginalDerivative_intervalIntegrable 𝔛 P A H ED u hs.1 hs.2)
    (fun s hs v => by
      simpa only [if_pos rfl] using
        complexFibreFrozenCorrectedTrajectory_integrated_smooth_test 𝔛 P A H ED v u hs)
    ht
  simpa only [if_pos rfl] using h

theorem complexFibreFrozenCorrectedOperator_eq_integratedHeat
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : X) :
    K₀ t u = complexFibreIntegratedHeatReal 𝔛 P A H t u := by
  simpa only [if_neg (ne_of_gt ht)] using
    complexFibreFrozenCorrectedTrajectory_eq_integratedHeat 𝔛 P A H ED u ⟨ht.le, htτ⟩

end ArithCoh.Archimedean.AtlasPort.UHG