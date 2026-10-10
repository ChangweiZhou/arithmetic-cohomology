module

public import RequestProject.Archimedean.LinearPMapNonzeroEigenspaces
public import RequestProject.Archimedean.ComplexFibreIntegratedLaplacianEigenvectors

/-! Positive eigenspaces of the original integrated Dolbeault operator in
degrees zero and one are canonically equivalent. Both operator domains remain
literal. The degree-zero eigenspace is also identified with its already proved
compact-resolvent eigenspace, giving finite multiplicity in both degrees.

This is not yet a degree-one spectral decomposition or heat-trace theorem.
Completeness of the degree-one eigenvectors and the corresponding heat/zeta
trace identity remain separate obligations. No Quillen comparison is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedPositiveDegreeComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H

/-- Actual eigenspace of dbar* dbar, including both domain conditions. -/
def complexFibreIntegratedWeakLaplacianEigenspace (lam : ℂ) : Submodule ℂ E :=
  partialCompositionEigenspace T (T).adjoint lam

/-- Actual eigenspace of dbar dbar*, including both domain conditions. -/
def complexFibreIntegratedWeakOneLaplacianEigenspace (lam : ℂ) : Submodule ℂ F :=
  partialCompositionEigenspace (T).adjoint T lam

local notation "E0" => complexFibreIntegratedWeakLaplacianEigenspace C σ hSmooth L P A H
local notation "E1" => complexFibreIntegratedWeakOneLaplacianEigenspace C σ hSmooth L P A H

theorem complexFibreIntegratedWeakLaplacianEigenspace_mem (lam : ℂ) (x : E) :
    x ∈ E0 lam ↔ ∃ hx : x ∈ (T).domain, ∃ hy : T ⟨x, hx⟩ ∈ (T).adjoint.domain,
      (T).adjoint ⟨T ⟨x, hx⟩, hy⟩ = lam • x :=
  mem_partialCompositionEigenspace T (T).adjoint lam x

theorem complexFibreIntegratedWeakOneLaplacianEigenspace_mem (lam : ℂ) (y : F) :
    y ∈ E1 lam ↔ ∃ hy : y ∈ (T).adjoint.domain,
      ∃ hx : (T).adjoint ⟨y, hy⟩ ∈ (T).domain,
        T ⟨(T).adjoint ⟨y, hy⟩, hx⟩ = lam • y :=
  mem_partialCompositionEigenspace (T).adjoint T lam y

/-- The degree-zero submodule retains the published domain-sensitive predicate. -/
theorem complexFibreIntegratedWeakLaplacianEigenvector_iff (lam : ℂ) (x : E) :
    ComplexFibreIntegratedWeakLaplacianEigenvector C σ hSmooth L P A H lam x ↔
      x ≠ 0 ∧ x ∈ E0 lam := by
  rw [complexFibreIntegratedWeakLaplacianEigenspace_mem]
  rfl

/-- Exact comparison of the two original operator orders at a nonzero eigenvalue. -/
def complexFibreIntegratedNonzeroDegreeEigenspaceEquiv (lam : ℂ) (hlam : lam ≠ 0) :
    E0 lam ≃ₗ[ℂ] E1 lam :=
  partialCompositionEigenspaceEquivSwap T (T).adjoint lam hlam

theorem complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_apply
    (lam : ℂ) (hlam : lam ≠ 0) (x : E0 lam) (hx : (x : E) ∈ (T).domain) :
    (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H lam hlam x : F) =
      T ⟨x.val, hx⟩ :=
  partialCompositionEigenspaceEquivSwap_apply T (T).adjoint lam hlam x hx

theorem complexFibreIntegratedNonzeroDegreeEigenspaceEquiv_symm_apply
    (lam : ℂ) (hlam : lam ≠ 0) (y : E1 lam) (hy : (y : F) ∈ (T).adjoint.domain) :
    ((complexFibreIntegratedNonzeroDegreeEigenspaceEquiv
      C σ hSmooth L P A H lam hlam).symm y : E) = lam⁻¹ • (T).adjoint ⟨y.val, hy⟩ :=
  partialCompositionEigenspaceEquivSwap_symm_apply T (T).adjoint lam hlam y hy

/-- The unbounded degree-zero eigenspace is exactly the already constructed
resolvent eigenspace, not an independent spectral model. -/
theorem complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
    (lam : ℂ) (hshift : 1 + lam ≠ 0) :
    E0 lam = complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H ((1 + lam)⁻¹) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hdom, hadj, he⟩ :=
      (complexFibreIntegratedWeakLaplacianEigenspace_mem C σ hSmooth L P A H lam x).mp hx
    have hr : x = R ((1 + lam) • x) :=
      complexFibreIntegratedWeakResolvent_shiftedEquation_unique C σ hSmooth L P A H
        ((1 + lam) • x) ⟨x, hdom⟩ hadj (by rw [he, add_smul, one_smul])
    have hs : (1 + lam) • R x = x := by rw [← map_smul, ← hr]
    have hi := congrArg (fun z : E => (1 + lam)⁻¹ • z) hs
    change (1 + lam)⁻¹ • ((1 + lam) • R x) = (1 + lam)⁻¹ • x at hi
    rw [inv_smul_smul₀ hshift] at hi
    exact Module.End.mem_eigenspace_iff.mpr hi
  · intro hx
    by_cases hx0 : x = 0
    · subst x
      exact (E0 lam).zero_mem
    · have hv : Module.End.HasEigenvector (R).toLinearMap ((1 + lam)⁻¹) x := ⟨hx, hx0⟩
      have he := complexFibreIntegratedResolventEigenvector_laplacian C σ hSmooth L P A H hv
      have heval : ((1 + lam)⁻¹)⁻¹ - 1 = lam := by rw [inv_inv]; ring
      rw [heval] at he
      exact ((complexFibreIntegratedWeakLaplacianEigenvector_iff
        C σ hSmooth L P A H lam x).mp he).2

theorem complexFibreIntegratedWeakLaplacianEigenspace_finiteDimensional
    (lam : ℂ) (hshift : 1 + lam ≠ 0) : FiniteDimensional ℂ (E0 lam) := by
  rw [complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent C σ hSmooth L P A H lam hshift]
  exact complexFibreIntegratedResolventEigenspace_finiteDimensional C σ hSmooth L P A H
    ((1 + lam)⁻¹) (inv_ne_zero hshift)

/-- Finite multiplicity in degree one follows from the actual degree-zero spectrum. -/
theorem complexFibreIntegratedWeakOneLaplacianEigenspace_finiteDimensional
    (lam : ℂ) (hlam : lam ≠ 0) (hshift : 1 + lam ≠ 0) : FiniteDimensional ℂ (E1 lam) := by
  letI := complexFibreIntegratedWeakLaplacianEigenspace_finiteDimensional
    C σ hSmooth L P A H lam hshift
  exact (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H lam hlam).finiteDimensional

/-- Equality of each nonzero spectral multiplicity in the two genuine degrees. -/
theorem complexFibreIntegratedNonzeroDegreeEigenspace_finrank
    (lam : ℂ) (hlam : lam ≠ 0) : Module.finrank ℂ (E0 lam) = Module.finrank ℂ (E1 lam) :=
  (complexFibreIntegratedNonzeroDegreeEigenspaceEquiv C σ hSmooth L P A H lam hlam).finrank_eq

end ArithCoh.Archimedean
