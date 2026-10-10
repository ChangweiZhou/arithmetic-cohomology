module

public import RequestProject.Archimedean.HeatSpectralCounting

/-! Counting the actual original Laplacian spectrum, with multiplicity,
from its constructed heat trace. No sorting or Weyl bound is supplied. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance heatSpectralCountingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H

def complexFibreIntegratedHeatSpectralCountingFunction (R : ℝ) : ℕ :=
  Nat.card (HeatZetaBridge.BoundedIndex eigenvalue R)

theorem complexFibreIntegratedHeat_boundedSpectrum_finite (R : ℝ) :
    Finite (HeatZetaBridge.BoundedIndex eigenvalue R) :=
  HeatZetaBridge.SpectralControl.boundedIndex_finite S R

theorem complexFibreIntegratedHeat_spectralCounting_le
    {R : ℝ} (hR : 0 < R) (hwindow : R⁻¹ ≤ 2 * τ) :
    (complexFibreIntegratedHeatSpectralCountingFunction C σ hSmooth L P A H R : ℝ) ≤
      Real.exp 1 * complexFibreIntegratedHeatSpectralGrowthConstant C σ hSmooth L P A H * R :=
  HeatZetaBridge.SpectralControl.boundedIndex_card_le S hR hwindow

end ArithCoh.Archimedean
