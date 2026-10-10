module

public import RequestProject.Archimedean.HeatSpectralGap

/-! A positive gap and exponential positive-spectrum decay for the original
Laplacian, derived from its constructed heat operator. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance heatSpectralGapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H

theorem exists_complexFibreIntegratedHeat_positiveSpectralGap :
    ∃ gap > 0, ∀ i : HeatZetaBridge.PositiveIndex eigenvalue,
      gap ≤ eigenvalue i.val :=
  HeatZetaBridge.SpectralControl.exists_positive_gap S

theorem exists_complexFibreIntegratedHeat_positiveTraceDecay :
    ∃ gap > 0, ∀ t : ℝ, 1 ≤ t →
      (∑' i : HeatZetaBridge.PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) ≤
        Real.exp (-(t-1)*gap) *
          (∑' i : HeatZetaBridge.PositiveIndex eigenvalue, Real.exp (-eigenvalue i.val)) :=
  HeatZetaBridge.SpectralControl.exists_positive_heat_decay S

end ArithCoh.Archimedean
