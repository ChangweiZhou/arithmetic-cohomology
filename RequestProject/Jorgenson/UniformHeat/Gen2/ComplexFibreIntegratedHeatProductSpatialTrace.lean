module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedProductDiagonal
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatProductSpatialTrace
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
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
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedProductDiagonal
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The actual spectral heat basis sum at s+t is attached to the literal
ordered spatial product of the corrected kernels at t and s. The actual
heat identification is an imported producer, with its validation gate;
no heat equality or trace estimate is assumed as a hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance heatProductSpatialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance heatProductSpatialIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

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
        complexFibreFrozenCorrectedProductDiagonalBound C σ hSmooth L P A H ED s t := by
  have hprod (u : E) : ((Op s).comp (Op t)) u = Heat (s+t) u := by
    calc
      _ = Heat s (Heat t u) := by
        change Op s (Op t u) = Heat s (Heat t u)
        rw [complexFibreFrozenCorrectedOperator_eq_integratedHeat
          C σ hSmooth L P A H ED hs hsτ (Op t u),
          complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ED ht htτ u]
      _ = _ := congrArg (fun T : E →L[ℂ] E => T u)
        (complexFibreIntegratedHeatReal_add C σ hSmooth L P A H hs.le ht.le).symm
  have hcoeff (i : I) : inner ℂ (B i) (((Op s).comp (Op t)) (B i)) =
      (Real.exp (-(s+t) * eigenvalue i) : ℂ) := by
    rw [hprod]
    exact complexFibreIntegratedHeatReal_basis_diagonal_coefficient
      C σ hSmooth L P A H (add_nonneg hs.le ht.le) i
  have hnorm (i : I) : ‖inner ℂ (B i) (((Op s).comp (Op t)) (B i))‖ =
      Real.exp (-(s+t) * eigenvalue i) := by
    rw [hcoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := complexFibreFrozenCorrectedOperator_product_spatial_diagonal
    C σ hSmooth L P A H ED s t hs hsτ ht htτ B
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

end ArithCoh.Archimedean.UHG.L