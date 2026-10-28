module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingActualHeatTrace
public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingActualZeroModes
public import RequestProject.Jorgenson.Surface.AtlasPort.MinimalHeatZetaInterface

/-!
# Positive heat trace comparison after subtracting ACTUAL harmonic modes

The original and scaled geometric short-time heat producers already
construct their complete spectra and zero-mode counts. The full
actual geometric heat trace under constant scaling, together with
the proved equality of the true harmonic kernel dimensions,
automatically yields equality of the positive-spectrum traces.

No positive-spectrum indexing equivalence, independent analytic
continuation, or Quillen metric hypothesis is required here.
This is the precise positive-heat input for the existing Mellin/zeta chain.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  𝔛 P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  𝔛 P A1 H

/-- Equality of the actual independently-indexed POSITIVE heat traces
for the literal area-scaled curve, with every harmonic zero mode removed.
All inputs are now geometric producers, not abstract hscale fields. -/
theorem complexFibreAreaScale_actual_positiveHeat_trace
    (t : ℝ) (ht : 0 < t) :
    (∑' j : HeatZetaBridge.PositiveIndex ev1,
      Real.exp (-t * ev1 j.val)) =
      ∑' i : HeatZetaBridge.PositiveIndex ev0,
        Real.exp (-(t * c⁻¹) * ev0 i.val) := by
  have hs1 :=
    (complexFibreIntegratedHeatSpectralControl
      𝔛 P A1 H).trace_eq_zeroModes_add_positive ht
  have hs0 :=
    (complexFibreIntegratedHeatSpectralControl
      𝔛 P A H).trace_eq_zeroModes_add_positive
        (mul_pos ht (inv_pos.mpr hc))
  have htrace := complexFibreIntegratedHeatReal_actual_areaScale_trace
    𝔛 P A H c hc t ht
  have hzero := complexFibreAreaScale_heatZeroIndex_card
    𝔛 P A H c hc
  change HeatZetaBridge.spectralTrace ev1 t =
    HeatZetaBridge.spectralTrace ev0 (t * c⁻¹) at htrace
  rw [hs1, hs0, hzero] at htrace
  exact add_left_cancel htrace

end ArithCoh.Archimedean.AtlasPort