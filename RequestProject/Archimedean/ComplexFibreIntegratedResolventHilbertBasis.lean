module

public import RequestProject.Archimedean.ComplexFibreIntegratedLaplacianEigenvectors
public import RequestProject.Archimedean.OrthogonalFamilyHilbertBasis

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

An actual Hilbert eigenbasis of the original integrated degree-zero
resolvent, built from the published dense finite-dimensional eigenspaces.
No countable enumeration, smooth representative, or heat bound is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedResolventBasisPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H
local notation "V" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H

local instance reconstructedResolventEigenspaceFiniteDimensional (μ : ℂ) :
    FiniteDimensional ℂ (V μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [complexFibreIntegratedResolventEigenspace_zero C σ hSmooth L P A H]
    infer_instance
  · exact complexFibreIntegratedResolventEigenspace_finiteDimensional C σ hSmooth L P A H μ hμ

def ComplexFibreIntegratedResolventBasisIndex := Σ μ : ℂ, Fin (Module.finrank ℂ (V μ))

def complexFibreIntegratedResolventHilbertBasis :
    HilbertBasis (ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H) ℂ E :=
  orthogonalFamilyHilbertBasis V (fun μ => stdOrthonormalBasis ℂ (V μ))
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A H).isSymmetric.orthogonalFamily_eigenspaces
    (complexFibreIntegratedResolventEigenspaces_dense C σ hSmooth L P A H)

local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H

theorem complexFibreIntegratedResolventHilbertBasis_mem (i : I) : B i ∈ V i.1 :=
  orthogonalFamilyHilbertBasis_mem V (fun μ => stdOrthonormalBasis ℂ (V μ)) _ _ i

theorem complexFibreIntegratedResolventHilbertBasis_hasEigenvector (i : I) :
    Module.End.HasEigenvector (R).toLinearMap i.1 (B i) := by
  refine ⟨complexFibreIntegratedResolventHilbertBasis_mem C σ hSmooth L P A H i, ?_⟩
  intro hz
  have hn := (B).orthonormal.1 i
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos (i : I) : 0 < i.1.re :=
  complexFibreIntegratedResolventEigenvalue_pos C σ hSmooth L P A H
    (Module.End.hasEigenvalue_of_hasEigenvector
      (complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P A H i))

theorem complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one (i : I) : i.1.re ≤ 1 :=
  complexFibreIntegratedResolventEigenvalue_le_one C σ hSmooth L P A H
    (Module.End.hasEigenvalue_of_hasEigenvector
      (complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P A H i))

def complexFibreIntegratedResolventBasisLaplacianEigenvalue (i : I) : ℝ := i.1.re⁻¹ - 1

theorem complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg (i : I) :
    0 ≤ complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H i := by
  exact sub_nonneg.mpr ((one_le_inv₀
    (complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos C σ hSmooth L P A H i)).mpr
      (complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one C σ hSmooth L P A H i))

theorem complexFibreIntegratedResolventHilbertBasis_laplacian (i : I) :
    ComplexFibreIntegratedWeakLaplacianEigenvector C σ hSmooth L P A H
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H i : ℂ) (B i) := by
  have hv := complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P A H i
  have hr := complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H
    (Module.End.hasEigenvalue_of_hasEigenvector hv)
  exact complexFibreIntegratedResolventEigenvector_laplacian_real C σ hSmooth L P A H (hr.symm ▸ hv)

end ArithCoh.Archimedean
