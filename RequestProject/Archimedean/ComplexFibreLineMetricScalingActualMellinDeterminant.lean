module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingActualPositiveHeatTrace
public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectralZeta
public import RequestProject.Archimedean.HeatConstructedZetaHeatIdentification

/-! Constant line-metric invariance of the actual spectral determinants.
The independently indexed spectra have the same proved positive heat function.
Their constructed Mellin continuations therefore agree near zero, including
the derivative and the actual complete degree-one spectral determinant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricMellinPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A Hd
local notation "S0" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "S1" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A Hd
local notation "E0" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A Hd
local notation "zeta0" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A H
local notation "zeta1" => complexFibreIntegratedSpectralZeta C σ hSmooth L P A Hd

theorem complexFibreLineMetricScale_actual_positiveHeatFunction
    (t : ℝ) (ht : 0 < t) :
    HeatZetaBridge.positiveHeatFunction ev1 t =
      HeatZetaBridge.positiveHeatFunction ev0 t := by
  rw [(S1).positiveHeatFunction_eq ht, (S0).positiveHeatFunction_eq ht]
  exact congrArg Complex.ofReal
    (complexFibreLineMetricScale_actual_positiveHeat_trace C σ hSmooth L P A H d hd t ht)

theorem complexFibreLineMetricScale_actual_spectralZeta_eventuallyEq_zero :
    zeta1 =ᶠ[𝓝 (0 : ℂ)] zeta0 :=
  HeatZetaBridge.constructedZetaContinuation_eventuallyEq_zero_of_positiveHeat
    S1 S0 E1 E0
    (complexFibreLineMetricScale_actual_positiveHeatFunction C σ hSmooth L P A H d hd)

theorem complexFibreLineMetricScale_actual_spectralZeta_deriv_zero :
    deriv zeta1 0 = deriv zeta0 0 :=
  (complexFibreLineMetricScale_actual_spectralZeta_eventuallyEq_zero
    C σ hSmooth L P A H d hd).deriv_eq

theorem complexFibreLineMetricScale_actual_zetaDeterminant :
    complexFibreIntegratedZetaDeterminant C σ hSmooth L P A Hd =
      complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H := by
  unfold complexFibreIntegratedZetaDeterminant
  rw [complexFibreLineMetricScale_actual_spectralZeta_deriv_zero]

theorem complexFibreLineMetricScale_actual_fullOneSpectralZeta_deriv_zero :
    deriv (complexFibreIntegratedFullOneSpectralZeta C σ hSmooth L P A Hd) 0 =
      deriv (complexFibreIntegratedFullOneSpectralZeta C σ hSmooth L P A H) 0 :=
  complexFibreLineMetricScale_actual_spectralZeta_deriv_zero C σ hSmooth L P A H d hd

theorem complexFibreLineMetricScale_actual_fullOneZetaDeterminant :
    complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A Hd =
      complexFibreIntegratedFullOneZetaDeterminant C σ hSmooth L P A H := by
  rw [complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero,
    complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero,
    complexFibreLineMetricScale_actual_zetaDeterminant]

end ArithCoh.Archimedean
