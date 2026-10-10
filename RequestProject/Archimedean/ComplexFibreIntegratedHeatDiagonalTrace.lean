module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatProductSpatialTrace
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedKernelSemigroup

/-! The actual original spectral heat trace equals the literal corrected
kernel diagonal. The pointwise half-time identity is proved from the
actual counted semigroup, continuous-kernel uniqueness and spatial
composition. The last theorem expresses the same trace as the finite
sum over the original chart planes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance diagonalTracePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance diagonalTraceIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H

theorem complexFibreIntegratedHeatReal_spectral_sum_diagonal_integral
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Integrable (fun x => Hcorr t x x) μ ∧
      Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      HasSum (fun i : I => (Real.exp (-t * eigenvalue i) : ℂ))
        (∫ x, Hcorr t x x ∂μ) ∧
      (((∑' i : I, Real.exp (-t * eigenvalue i)) : ℝ) : ℂ) =
        (∫ x, Hcorr t x x ∂μ) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤
        complexFibreFrozenCorrectedProductDiagonalBound C σ hSmooth L P A H (t/2) (t/2) := by
  have hh : 0 < t/2 := half_pos ht
  have hhτ : t/2 ≤ τ := by linarith
  have h := complexFibreIntegratedHeatReal_spectral_sum_product_spatial_integral
    C σ hSmooth L P A H (t/2) (t/2) hh hhτ hh hhτ
  have heq : (fun x => ∫ y, Hcorr (t/2) x y * Hcorr (t/2) y x ∂μ) =
      (fun x => Hcorr t x x) := by
    funext x
    exact (complexFibreFrozenCorrectedCountedKernel_diagonal_half_time
      C σ hSmooth L P A H ht htτ x).symm
  rw [heq] at h
  simpa only [add_halves] using h

theorem complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (((∑' i : I, Real.exp (-t * eigenvalue i)) : ℝ) : ℂ) =
      ∑ i : P.frames, ∫ z : ℂ, Hcorr t (i,z) (i,z) := by
  have h := complexFibreIntegratedHeatReal_spectral_sum_diagonal_integral
    C σ hSmooth L P A H ht htτ
  exact h.2.2.2.1.trans (integral_finiteChartPlaneMeasure P.frames
    (fun x => Hcorr t x x) h.1)

end ArithCoh.Archimedean
