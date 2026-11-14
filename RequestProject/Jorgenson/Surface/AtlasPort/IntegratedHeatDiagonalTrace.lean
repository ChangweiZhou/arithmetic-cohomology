module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatProductSpatialTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedKernelSemigroup

/-! The actual original spectral heat trace equals the literal corrected
kernel diagonal. The pointwise half-time identity is proved from the
actual counted semigroup, continuous-kernel uniqueness and spatial
composition. The last theorem expresses the same trace as the finite
sum over the original chart planes. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance diagonalTraceIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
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
        complexFibreFrozenCorrectedProductDiagonalBound 𝔛 P A H (t/2) (t/2) := by
  have hh : 0 < t/2 := half_pos ht
  have hhτ : t/2 ≤ τ := by linarith
  have h := complexFibreIntegratedHeatReal_spectral_sum_product_spatial_integral
    𝔛 P A H (t/2) (t/2) hh hhτ hh hhτ
  have heq : (fun x => ∫ y, Hcorr (t/2) x y * Hcorr (t/2) y x ∂μ) =
      (fun x => Hcorr t x x) := by
    funext x
    exact (complexFibreFrozenCorrectedCountedKernel_diagonal_half_time
      𝔛 P A H ht htτ x).symm
  rw [heq] at h
  simpa only [add_halves] using h

theorem complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    (((∑' i : I, Real.exp (-t * eigenvalue i)) : ℝ) : ℂ) =
      ∑ i : P.frames, ∫ z : ℂ, Hcorr t (i,z) (i,z) := by
  have h := complexFibreIntegratedHeatReal_spectral_sum_diagonal_integral
    𝔛 P A H ht htτ
  exact h.2.2.2.1.trans (integral_finiteChartPlaneMeasure P.frames
    (fun x => Hcorr t x x) h.1)

end ArithCoh.Archimedean.AtlasPort