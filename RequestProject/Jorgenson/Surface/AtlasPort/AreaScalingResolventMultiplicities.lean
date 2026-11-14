module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingLaplacianEigenEquiv

/-!
# The genuine geometric resolvent eigenspace multiplicities under area scaling

This uses the already proved equality of the original unbounded
T*T eigenspace with the ACTUAL weak compact-resolvent eigenspace,
and the newly constructed geometrical T*T eigenspace equivalence.
It does not identify two arbitrarily indexed Hilbert bases and does not
invent a spectrum-scaling field in a modelled spectral-control structure.

The shift-nonzero conditions are explicit: for a true positive
Laplacian eigenvalue they follow from positivity. They are not
independent Riemann--Roch or Quillen hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc

/-- Actual geometric compact resolvent eigenspace multiplicities under cA.
This compares true (1+T*T)^(-1), not a copied sequence of eigenvalue labels. -/
theorem complexFibreIntegratedResolventEigenspace_areaScale_finrank
    (lam : ℂ) (hshift0 : 1 + lam ≠ 0)
    (hshift1 : 1 + (((c : ℂ)⁻¹) * lam) ≠ 0) :
    Module.finrank ℂ
      (complexFibreIntegratedResolventEigenspace 𝔛 P A H ((1 + lam)⁻¹)) =
    Module.finrank ℂ
      (complexFibreIntegratedResolventEigenspace 𝔛 P A1 H
        ((1 + (((c : ℂ)⁻¹) * lam))⁻¹)) := by
  rw [
    ← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
        𝔛 P A H lam hshift0,
    ← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
        𝔛 P A1 H (((c : ℂ)⁻¹) * lam) hshift1]
  exact complexFibreIntegratedWeakLaplacianEigenspace_areaScale_finrank
    𝔛 P A H c hc lam

end ArithCoh.Archimedean.AtlasPort