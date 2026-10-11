module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingActualMellinDeterminant
public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantLineMetricScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantSpectralNorm

/-! The actual determinant spectral norm under constant line-metric scaling.
The canonical map comes from the original H0 and H1 class identities. Its L2
factor is combined with the independently proved invariance of the actual
degree-one zeta determinant. No spectral compatibility premise is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance determinantLineSpectralScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H
local notation "e" => complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
  C σ hSmooth L P A H d hd
local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "n1" => Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)
local notation "N0" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H
local notation "Nd" => complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A Hd

theorem complexFibreIntegratedCohomologySpectralLogScale_lineMetricScale :
    complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P A Hd =
      complexFibreIntegratedCohomologySpectralLogScale C σ hSmooth L P A H := by
  unfold complexFibreIntegratedCohomologySpectralLogScale
  rw [complexFibreLineMetricScale_actual_fullOneZetaDeterminant]

/-- Exact norm law on every vector of the original genuine cohomological
determinant, including zero and either sign of the Euler characteristic. -/
theorem complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_spectralNorm
    (t : DetH) :
    Nd (e t) = ((Real.sqrt d) ^ n0 / (Real.sqrt d) ^ n1) * N0 t := by
  unfold complexFibreIntegratedCohomologySpectralNorm
  rw [complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_norm,
    complexFibreIntegratedCohomologySpectralLogScale_lineMetricScale]
  exact mul_assoc _ _ _

/-- The ratio is independent of the choice of nonzero determinant generator. -/
theorem complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_spectralNorm_ratio
    {t : DetH} (ht : t ≠ 0) :
    Nd (e t) / N0 t = (Real.sqrt d) ^ n0 / (Real.sqrt d) ^ n1 := by
  have hn : N0 t ≠ 0 :=
    (complexFibreIntegratedCohomologySpectralNorm_pos C σ hSmooth L P A H ht).ne'
  rw [complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_spectralNorm,
    mul_div_cancel_right₀ _ hn]

end ArithCoh.Archimedean
