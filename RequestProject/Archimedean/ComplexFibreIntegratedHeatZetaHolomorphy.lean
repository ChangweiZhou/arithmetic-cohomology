module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaContinuation
public import RequestProject.Archimedean.HeatConstructedZetaHolomorphy

/-! Holomorphy of the original spectral zeta on the half-plane provided by
its actual square-root heat remainder, with only the pole at one removed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHeatZetaHolomorphyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H
local notation "E" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A H

theorem complexFibreIntegratedSpectralZeta_differentiableAt
    {s : ℂ} (hs : -(1 / (2 : ℝ)) < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H) s := by
  apply HeatZetaBridge.constructedZetaContinuation_differentiableAt S E
  · simpa only [complexFibreIntegratedHeatTwoTermExpansion_exponent] using hs
  · exact hs1

theorem complexFibreIntegratedSpectralZeta_analyticOnNhd :
    AnalyticOnNhd ℂ (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H)
      ({s : ℂ | -(1 / (2 : ℝ)) < s.re} \ {1}) := by
  simpa only [HeatZetaBridge.twoTermZetaHolomorphyRegion,
    complexFibreIntegratedHeatTwoTermExpansion_exponent] using
    HeatZetaBridge.constructedZetaContinuation_analyticOnNhd S E

end ArithCoh.Archimedean
