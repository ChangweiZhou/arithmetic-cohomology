module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatZeroModes
public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingResolventMultiplicities

/-!
# True zero-mode multiplicity invariance for geometric area scaling

The existing zero-index equivalence identifies the original heat zero
modes with the 1-eigenspace of its actual compact resolvent. The
checked cA resolvent multiplicity theorem at Laplacian eigenvalue zero
then proves zero-mode cardinality equality. No chosen bijection between
the original and scaled *full* spectral index types is introduced.

This is needed to compare the positive heat traces and Mellin/zeta
continuations after the all-time full geometric heat-trace identity.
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

/-- The original and literal scaled complex-curve heat operators have
EXACTLY the same number of harmonic zero modes, derived from the
actual zero-resolvent correspondence and verified eigenspace finrank
transport. This is integer equality, not rationalized Picard equality. -/
theorem complexFibreAreaScale_heatZeroIndex_card :
    Nat.card (HeatZetaBridge.ZeroIndex ev1) =
      Nat.card (HeatZetaBridge.ZeroIndex ev0) := by
  rw [complexFibreIntegratedHeatZeroIndex_card_resolventOne
    𝔛 P A1 H,
    complexFibreIntegratedHeatZeroIndex_card_resolventOne
      𝔛 P A H]
  have hr := complexFibreIntegratedResolventEigenspace_areaScale_finrank
    𝔛 P A H c hc (0 : ℂ) (by norm_num) (by norm_num)
  rw [mul_zero, add_zero, inv_one] at hr
  exact hr.symm

end ArithCoh.Archimedean.AtlasPort