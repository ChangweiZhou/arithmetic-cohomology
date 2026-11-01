module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingTransportedResolventBasis
public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingLaplacianEigen

/-!
# M2: the genuinely transported basis is an eigenfamily of the scaled
# ORIGINAL unbounded Laplacian

This module connects TWO independently constructed and audited producers
now present on main:
- the original compact-resolvent Hilbert basis B_A, whose vectors satisfy
  the domain-exact eigen-equation for the literal T_A* T_A;
- the actual completed Hilbert unitary U_c and its transported COMPLETE
  Hilbert basis B' = U_c B_A on the literal cA Hilbert space.

The original domain-exact spectral scaling theorem then shows every B'_i
lies in the genuine T_(cA)* T_(cA) eigenspace for lambda_i/c. There is
no independently postulated hscale relation or bijection between arbitrary
Hilbert-basis index sets. This is not yet a theorem identifying the
scaled geometric heat semigroup, its trace or the Quillen norm.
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
local notation "E0" => ComplexFibreLineL2 𝔛 P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  𝔛 P A H c hc
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  𝔛 P A H

/-- Each original resolvent-basis vector is in the original unbounded
Laplacian eigenspace. This is the actual domain-exact theorem already
proved by the geometric compact-resolvent branch. -/
theorem complexFibreOriginalResolventBasis_mem_originalLaplacian
    (i : I) :
    B i ∈ complexFibreIntegratedWeakLaplacianEigenspace
      𝔛 P A H ((ev i : ℝ) : ℂ) := by
  exact ((complexFibreIntegratedWeakLaplacianEigenvector_iff
    𝔛 P A H ((ev i : ℝ) : ℂ) (B i)).mp
      (complexFibreIntegratedResolventHilbertBasis_laplacian
        𝔛 P A H i)).2

/-- The **genuine transported complete Hilbert-basis vector** belongs
to the domain-exact eigenspace of the ORIGINAL rescaled T* T, with
eigenvalue lambda_i/c. No independent spectral-array assumption. -/
theorem complexFibreAreaScaleTransportedBasis_mem_originalScaledLaplacian
    (i : I) :
    BT i ∈ complexFibreIntegratedWeakLaplacianEigenspace
      𝔛 P A1 H (((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ)) := by
  rw [complexFibreAreaScaleTransportedResolventHilbertBasis_apply
    𝔛 P A H c hc i]
  exact complexFibreIntegratedWeakLaplacianEigen_areaScale_forward
    𝔛 P A H c hc ((ev i : ℝ) : ℂ) (B i)
      (complexFibreOriginalResolventBasis_mem_originalLaplacian
        𝔛 P A H i)

end ArithCoh.Archimedean.AtlasPort