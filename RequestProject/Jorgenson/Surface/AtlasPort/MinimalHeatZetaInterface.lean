module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatSpectralGrowth
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatDiagonalTrace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Order

public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface

/-! An additive interface for the actual analytic frontier. The heat trace
uses its full multiplicity index, and all zero modes are split off explicitly.
The two-term expansion has a named constant coefficient and any positive
remainder exponent. No expansion or zeta continuation for the actual curve
is asserted here. The final metric equivalence retains the derivative of the
specified continued zeta in the norm itself and exposes the necessary map
norm identity. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort
-- `HeatZetaBridge` is scheme-free: the original one is used (imported below).

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance minimalHeatZetaIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H

/-- This record is constructed from actual accepted producers. It has no
supplied asymptotic, spectral summability, or heat-identification premise. -/
def complexFibreIntegratedHeatSpectralControl : HeatZetaBridge.SpectralControl eigenvalue where
  eigenvalue_nonneg := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H
  heat_summable := fun t ht =>
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound 𝔛 P A H ht).1
  time := 2 * τ
  time_pos := mul_pos (by norm_num) (complexFibreFrozenResidualResolventTime_pos 𝔛 P A H)
  growth := complexFibreIntegratedHeatSpectralGrowthConstant 𝔛 P A H
  growth_nonneg := complexFibreIntegratedHeatSpectralGrowthConstant_nonneg 𝔛 P A H
  trace_le := fun t ht htτ =>
    complexFibreIntegratedHeatReal_spectral_sum_le_inverseTime 𝔛 P A H ht htτ

theorem complexFibreIntegratedHeatSpectralControl_diagonal {t : ℝ}
    (ht : 0 < t) (htτ : t ≤ τ) :
    (HeatZetaBridge.spectralTrace eigenvalue t : ℂ) =
      ∑ i : P.frames, ∫ z : ℂ,
        complexFibreFrozenCorrectedCountedKernel 𝔛 P A H t (i,z) (i,z) :=
  complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal 𝔛 P A H ht htτ

theorem complexFibreIntegratedHeatSpectralControl_zeroModes_finite :
    Finite (HeatZetaBridge.ZeroIndex eigenvalue) :=
  (complexFibreIntegratedHeatSpectralControl 𝔛 P A H).zeroIndex_finite

theorem complexFibreIntegratedHeatSpectralControl_trace_split {t : ℝ} (ht : 0 < t) :
    HeatZetaBridge.spectralTrace eigenvalue t =
      (Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) : ℝ) +
      ∑' i : HeatZetaBridge.PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) :=
  (complexFibreIntegratedHeatSpectralControl 𝔛 P A H).trace_eq_zeroModes_add_positive ht

end ArithCoh.Archimedean.AtlasPort