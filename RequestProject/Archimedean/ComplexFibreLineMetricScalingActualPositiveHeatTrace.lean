module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingActualHeatTrace
public import RequestProject.Archimedean.ComplexFibreIntegratedH0LineMetricScaling
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZeroModes
public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface

/-! Positive heat trace invariance under constant line-metric scaling.

The actual H0 class identity preserves dimension. Its established isometries
with the two original resolvent eigenspaces at one identify the actual zero
mode counts, with no spectral index matching. Subtracting these counts from
the proved full trace equality gives equality of the independently indexed
positive heat traces. This source stops before Mellin or zeta continuation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricPositiveHeatTracePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "H00" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "H01" => ComplexFibreIntegratedH0 C σ hSmooth L P A Hd
local notation "R00" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H (1 : ℂ)
local notation "R01" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A Hd (1 : ℂ)
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A Hd

/-- Equality of the actual zero-mode counts follows from original H0 class
transport and the original H0/resolvent-one comparisons. -/
theorem complexFibreLineMetricScale_heatZeroIndex_card :
    Nat.card (HeatZetaBridge.ZeroIndex ev1) =
      Nat.card (HeatZetaBridge.ZeroIndex ev0) := by
  rw [complexFibreIntegratedHeatZeroIndex_card_resolventOne C σ hSmooth L P A Hd,
    complexFibreIntegratedHeatZeroIndex_card_resolventOne C σ hSmooth L P A H]
  calc
    Module.finrank ℂ R01 = Module.finrank ℂ H01 :=
      (complexFibreIntegratedH0IsometryResolventOne
        C σ hSmooth L P A Hd).toLinearEquiv.finrank_eq.symm
    _ = Module.finrank ℂ H00 :=
      (complexFibreIntegratedH0LineMetricScaleEquiv
        C σ hSmooth L P A H d hd).finrank_eq.symm
    _ = Module.finrank ℂ R00 :=
      (complexFibreIntegratedH0IsometryResolventOne
        C σ hSmooth L P A H).toLinearEquiv.finrank_eq

/-- The positive heat traces of the two actual original spectra agree at
every positive time, after removing their proved equal harmonic mode counts. -/
theorem complexFibreLineMetricScale_actual_positiveHeat_trace
    (t : ℝ) (ht : 0 < t) :
    (∑' j : HeatZetaBridge.PositiveIndex ev1, Real.exp (-t * ev1 j.val)) =
      ∑' i : HeatZetaBridge.PositiveIndex ev0, Real.exp (-t * ev0 i.val) := by
  have hs1 := (complexFibreIntegratedHeatSpectralControl
    C σ hSmooth L P A Hd).trace_eq_zeroModes_add_positive ht
  have hs0 := (complexFibreIntegratedHeatSpectralControl
    C σ hSmooth L P A H).trace_eq_zeroModes_add_positive ht
  have htrace := complexFibreIntegratedHeatReal_actual_lineMetricScale_trace
    C σ hSmooth L P A H d hd t ht
  have hzero := complexFibreLineMetricScale_heatZeroIndex_card
    C σ hSmooth L P A H d hd
  change HeatZetaBridge.spectralTrace ev1 t = HeatZetaBridge.spectralTrace ev0 t at htrace
  rw [hs1, hs0, hzero] at htrace
  exact add_left_cancel htrace

end ArithCoh.Archimedean
