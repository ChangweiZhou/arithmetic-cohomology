module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatProductSpatialTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedKernelSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatDiagonalTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedProductDiagonal
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreIntegratedHeatProductSpatialTrace

/-! The actual original spectral heat trace equals the literal corrected
kernel diagonal. The pointwise half-time identity is proved from the
actual counted semigroup, continuous-kernel uniqueness and spatial
composition. The last theorem expresses the same trace as the finite
sum over the original chart planes. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance diagonalTraceIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H

theorem complexFibreIntegratedHeatReal_spectral_sum_diagonal_integral
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Integrable (fun x => Hcorr t x x) μ ∧
      Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      HasSum (fun i : I => (Real.exp (-t * eigenvalue i) : ℂ))
        (∫ x, Hcorr t x x ∂μ) ∧
      (((∑' i : I, Real.exp (-t * eigenvalue i)) : ℝ) : ℂ) =
        (∫ x, Hcorr t x x ∂μ) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤
        complexFibreFrozenCorrectedProductDiagonalBound 𝔛 P A H ED (t/2) (t/2) := by
  have hh : 0 < t/2 := half_pos ht
  have hhτ : t/2 ≤ τ := by linarith
  have h := complexFibreIntegratedHeatReal_spectral_sum_product_spatial_integral
    𝔛 P A H ED (t/2) (t/2) hh hhτ hh hhτ
  have heq : (fun x => ∫ y, Hcorr (t/2) x y * Hcorr (t/2) y x ∂μ) =
      (fun x => Hcorr t x x) := by
    funext x
    exact (complexFibreFrozenCorrectedCountedKernel_diagonal_half_time
      𝔛 P A H ED ht htτ x).symm
  rw [heq] at h
  simpa only [add_halves] using h

end ArithCoh.Archimedean.AtlasPort.UHG.L