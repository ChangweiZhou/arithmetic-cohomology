module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingActualPositiveHeatTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedZetaDeterminant
public import RequestProject.Archimedean.HeatConstructedZetaHeatScaling

/-! Determinant scaling for the literal area-scaled geometric operator.
The two independently chosen geometric spectral bases are retained. Their
proved positive heat trace identity gives equal Mellin transforms with an
auxiliary multiplied family. Analytic uniqueness, rather than an assumed
pointwise eigenvalue matching, supplies the zeta derivative and determinant
ratio. This is a spectral determinant law, not an anomaly or DRR isometry. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace


namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A1 H
local notation "S0" => complexFibreIntegratedHeatSpectralControl 𝔛 P A H
local notation "S1" => complexFibreIntegratedHeatSpectralControl 𝔛 P A1 H
local notation "E0" => complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H
local notation "E1" => complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A1 H
local notation "Z0" => complexFibreIntegratedHeatZetaContinuation 𝔛 P A H
local notation "zeta0" => complexFibreIntegratedSpectralZeta 𝔛 P A H
local notation "zeta1" => complexFibreIntegratedSpectralZeta 𝔛 P A1 H

theorem complexFibreAreaScale_actual_positiveHeatFunction (t : ℝ) (ht : 0 < t) :
    HeatZetaBridge.positiveHeatFunction ev1 t =
      HeatZetaBridge.positiveHeatFunction ev0 (t * c⁻¹) := by
  rw [(S1).positiveHeatFunction_eq ht,
    (S0).positiveHeatFunction_eq (mul_pos ht (inv_pos.mpr hc))]
  exact congrArg Complex.ofReal
    (complexFibreAreaScale_actual_positiveHeat_trace 𝔛 P A H c hc t ht)

theorem complexFibreAreaScale_actual_spectralZeta_deriv_zero :
    deriv zeta1 0 = deriv zeta0 0 - (Real.log c⁻¹ : ℂ) * (Z0).zeta 0 :=
  HeatZetaBridge.constructedZetaContinuation_deriv_zero_of_heat_scaling
    S0 S1 E0 E1 c⁻¹ (inv_pos.mpr hc)
    (complexFibreAreaScale_actual_positiveHeatFunction 𝔛 P A H c hc)

theorem complexFibreAreaScale_actual_zetaDeterminant_ratio :
    complexFibreIntegratedZetaDeterminant 𝔛 P A1 H /
        complexFibreIntegratedZetaDeterminant 𝔛 P A H =
      (c⁻¹) ^ ((E0).constantTerm - (Nat.card (HeatZetaBridge.ZeroIndex ev0) : ℝ)) :=
  HeatZetaBridge.constructedZetaDeterminant_ratio_of_heat_scaling
    S0 S1 E0 E1 c⁻¹ (inv_pos.mpr hc)
    (complexFibreAreaScale_actual_positiveHeatFunction 𝔛 P A H c hc)

end ArithCoh.Archimedean.AtlasPort