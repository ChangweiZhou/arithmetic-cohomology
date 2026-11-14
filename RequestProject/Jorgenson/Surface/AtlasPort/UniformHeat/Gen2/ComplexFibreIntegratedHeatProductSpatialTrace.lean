module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedProductDiagonal
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatProductSpatialTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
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
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenCorrectedProductDiagonal
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The actual spectral heat basis sum at s+t is attached to the literal
ordered spatial product of the corrected kernels at t and s. The actual
heat identification is an imported producer, with its validation gate;
no heat equality or trace estimate is assumed as a hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance heatProductSpatialIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "Op" => complexFibreFrozenCorrectedOperator 𝔛 P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H

/-- A genuine two-time geometric heat-trace attachment. Both factors are
positive and lie in the constructed corrected-kernel time interval. -/
theorem complexFibreIntegratedHeatReal_spectral_sum_product_spatial_integral
    (s t : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) (ht : 0 < t) (htτ : t ≤ τ) :
    Integrable (fun x => ∫ y, Hcorr t x y * Hcorr s y x ∂μ) μ ∧
      Summable (fun i : I => Real.exp (-(s+t) * eigenvalue i)) ∧
      HasSum (fun i : I => (Real.exp (-(s+t) * eigenvalue i) : ℂ))
        (∫ x, ∫ y, Hcorr t x y * Hcorr s y x ∂μ ∂μ) ∧
      (((∑' i : I, Real.exp (-(s+t) * eigenvalue i)) : ℝ) : ℂ) =
        (∫ x, ∫ y, Hcorr t x y * Hcorr s y x ∂μ ∂μ) ∧
      (∑' i : I, Real.exp (-(s+t) * eigenvalue i)) ≤
        complexFibreFrozenCorrectedProductDiagonalBound 𝔛 P A H ED s t := by
  have hprod (u : E) : ((Op s).comp (Op t)) u = Heat (s+t) u := by
    calc
      _ = Heat s (Heat t u) := by
        change Op s (Op t u) = Heat s (Heat t u)
        rw [complexFibreFrozenCorrectedOperator_eq_integratedHeat
          𝔛 P A H ED hs hsτ (Op t u),
          complexFibreFrozenCorrectedOperator_eq_integratedHeat 𝔛 P A H ED ht htτ u]
      _ = _ := congrArg (fun T : E →L[ℂ] E => T u)
        (complexFibreIntegratedHeatReal_add 𝔛 P A H hs.le ht.le).symm
  have hcoeff (i : I) : inner ℂ (B i) (((Op s).comp (Op t)) (B i)) =
      (Real.exp (-(s+t) * eigenvalue i) : ℂ) := by
    rw [hprod]
    exact complexFibreIntegratedHeatReal_basis_diagonal_coefficient
      𝔛 P A H (add_nonneg hs.le ht.le) i
  have hnorm (i : I) : ‖inner ℂ (B i) (((Op s).comp (Op t)) (B i))‖ =
      Real.exp (-(s+t) * eigenvalue i) := by
    rw [hcoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := complexFibreFrozenCorrectedOperator_product_spatial_diagonal
    𝔛 P A H ED s t hs hsτ ht htτ B
  have hsummable : Summable (fun i : I => Real.exp (-(s+t) * eigenvalue i)) := by
    simpa only [hnorm] using h.2.1
  have hsum : HasSum (fun i : I => (Real.exp (-(s+t) * eigenvalue i) : ℂ))
      (∫ x, ∫ y, Hcorr t x y * Hcorr s y x ∂μ ∂μ) := by
    simpa only [hcoeff] using h.2.2.1
  have hreal : HasSum (fun i : I => (Real.exp (-(s+t) * eigenvalue i) : ℂ))
      (((∑' i : I, Real.exp (-(s+t) * eigenvalue i)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hsummable.hasSum
  refine ⟨h.1,hsummable,hsum,hreal.unique hsum,?_⟩
  simpa only [hnorm] using h.2.2.2

end ArithCoh.Archimedean.AtlasPort.UHG.L