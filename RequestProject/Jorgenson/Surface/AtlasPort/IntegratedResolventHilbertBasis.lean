module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLaplacianEigenvectors
public import RequestProject.Archimedean.OrthogonalFamilyHilbertBasis

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

An actual Hilbert eigenbasis of the original integrated degree-zero
resolvent, built from the published dense finite-dimensional eigenspaces.
No countable enumeration, smooth representative, or heat bound is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "R" => complexFibreIntegratedWeakResolvent 𝔛 P A H
local notation "V" => complexFibreIntegratedResolventEigenspace 𝔛 P A H

local instance reconstructedResolventEigenspaceFiniteDimensional (μ : ℂ) :
    FiniteDimensional ℂ (V μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [complexFibreIntegratedResolventEigenspace_zero 𝔛 P A H]
    infer_instance
  · exact complexFibreIntegratedResolventEigenspace_finiteDimensional 𝔛 P A H μ hμ

def ComplexFibreIntegratedResolventBasisIndex := Σ μ : ℂ, Fin (Module.finrank ℂ (V μ))

def complexFibreIntegratedResolventHilbertBasis :
    HilbertBasis (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) ℂ E :=
  orthogonalFamilyHilbertBasis V (fun μ => stdOrthonormalBasis ℂ (V μ))
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H).isSymmetric.orthogonalFamily_eigenspaces
    (complexFibreIntegratedResolventEigenspaces_dense 𝔛 P A H)

local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H

theorem complexFibreIntegratedResolventHilbertBasis_mem (i : I) : B i ∈ V i.1 :=
  orthogonalFamilyHilbertBasis_mem V (fun μ => stdOrthonormalBasis ℂ (V μ)) _ _ i

theorem complexFibreIntegratedResolventHilbertBasis_hasEigenvector (i : I) :
    Module.End.HasEigenvector (R).toLinearMap i.1 (B i) := by
  refine ⟨complexFibreIntegratedResolventHilbertBasis_mem 𝔛 P A H i, ?_⟩
  intro hz
  have hn := (B).orthonormal.1 i
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos (i : I) : 0 < i.1.re :=
  complexFibreIntegratedResolventEigenvalue_pos 𝔛 P A H
    (Module.End.hasEigenvalue_of_hasEigenvector
      (complexFibreIntegratedResolventHilbertBasis_hasEigenvector 𝔛 P A H i))

theorem complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one (i : I) : i.1.re ≤ 1 :=
  complexFibreIntegratedResolventEigenvalue_le_one 𝔛 P A H
    (Module.End.hasEigenvalue_of_hasEigenvector
      (complexFibreIntegratedResolventHilbertBasis_hasEigenvector 𝔛 P A H i))

def complexFibreIntegratedResolventBasisLaplacianEigenvalue (i : I) : ℝ := i.1.re⁻¹ - 1

theorem complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg (i : I) :
    0 ≤ complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i := by
  exact sub_nonneg.mpr ((one_le_inv₀
    (complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos 𝔛 P A H i)).mpr
      (complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one 𝔛 P A H i))

theorem complexFibreIntegratedResolventHilbertBasis_laplacian (i : I) :
    ComplexFibreIntegratedWeakLaplacianEigenvector 𝔛 P A H
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i : ℂ) (B i) := by
  have hv := complexFibreIntegratedResolventHilbertBasis_hasEigenvector 𝔛 P A H i
  have hr := complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H
    (Module.End.hasEigenvalue_of_hasEigenvector hv)
  exact complexFibreIntegratedResolventEigenvector_laplacian_real 𝔛 P A H (hr.symm ▸ hv)

end ArithCoh.Archimedean.AtlasPort