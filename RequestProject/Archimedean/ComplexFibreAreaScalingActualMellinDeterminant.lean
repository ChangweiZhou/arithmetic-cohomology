module

public import RequestProject.Archimedean.ComplexFibreAreaScalingActualPositiveHeatTrace
public import RequestProject.Archimedean.ComplexFibreIntegratedZetaDeterminant
public import RequestProject.Archimedean.HeatConstructedZetaHeatScaling

/-! Determinant scaling for the literal area-scaled geometric operator.
The two independently chosen geometric spectral bases are retained. Their
proved positive heat trace identity gives equal Mellin transforms with an
auxiliary multiplied family. Analytic uniqueness, rather than an assumed
pointwise eigenvalue matching, supplies the zeta derivative and determinant
ratio. This is a spectral determinant law, not an anomaly or DRR isometry. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualMellinScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A1 H
local notation "S0" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "S1" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A1 H
local notation "E0" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A1 H
local notation "Z0" => complexFibreIntegratedHeatZetaContinuation C σ hSmooth L P A H
local notation "zeta0" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A H
local notation "zeta1" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A1 H

theorem complexFibreAreaScale_actual_positiveHeatFunction (t : ℝ) (ht : 0 < t) :
    HeatZetaBridge.positiveHeatFunction ev1 t =
      HeatZetaBridge.positiveHeatFunction ev0 (t * c⁻¹) := by
  rw [(S1).positiveHeatFunction_eq ht,
    (S0).positiveHeatFunction_eq (mul_pos ht (inv_pos.mpr hc))]
  exact congrArg Complex.ofReal
    (complexFibreAreaScale_actual_positiveHeat_trace C σ hSmooth L P A H c hc t ht)

theorem complexFibreAreaScale_actual_spectralZeta_deriv_zero :
    deriv zeta1 0 = deriv zeta0 0 - (Real.log c⁻¹ : ℂ) * (Z0).zeta 0 :=
  HeatZetaBridge.constructedZetaContinuation_deriv_zero_of_heat_scaling
    S0 S1 E0 E1 c⁻¹ (inv_pos.mpr hc)
    (complexFibreAreaScale_actual_positiveHeatFunction C σ hSmooth L P A H c hc)

theorem complexFibreAreaScale_actual_zetaDeterminant_ratio :
    complexFibreIntegratedZetaDeterminant C σ hSmooth L P A1 H /
        complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H =
      (c⁻¹) ^ ((E0).constantTerm - (Nat.card (HeatZetaBridge.ZeroIndex ev0) : ℝ)) :=
  HeatZetaBridge.constructedZetaDeterminant_ratio_of_heat_scaling
    S0 S1 E0 E1 c⁻¹ (inv_pos.mpr hc)
    (complexFibreAreaScale_actual_positiveHeatFunction C σ hSmooth L P A H c hc)

end ArithCoh.Archimedean
