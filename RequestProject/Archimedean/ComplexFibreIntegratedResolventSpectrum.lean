module

public import RequestProject.Archimedean.ComplexFibreIntegratedWeakResolvent
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactSelfAdjointSpectrum

/-!
# Spectrum of the actual integrated weak Dolbeault resolvent

These eigenspaces belong to `J J†` on the original integrated degree-zero
Hilbert completion. Their span is dense, each nonzero eigenspace is finite
dimensional, and every eigenvalue is real and strictly positive. The existing
contraction estimate also bounds every eigenvalue by one.

There is no supplied spectral model, smoothness assertion, eigenvalue-growth
estimate, zeta continuation or determinant assertion in this construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedResolventSpectrumPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H

/-- The eigenspaces are subspaces of the original integrated Hilbert completion. -/
def complexFibreIntegratedResolventEigenspace (μ : ℂ) : Submodule ℂ E :=
  Module.End.eigenspace (R).toLinearMap μ

theorem complexFibreIntegratedResolventEigenspaces_orthogonalComplement_eq_bot :
    (⨆ μ, complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (complexFibreIntegratedWeakResolvent_isCompactOperator C σ hSmooth L P A H)
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A H).isSymmetric

theorem complexFibreIntegratedResolventEigenspaces_dense :
    (⨆ μ, complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H μ).topologicalClosure =
      ⊤ :=
  ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top
    (complexFibreIntegratedWeakResolvent_isCompactOperator C σ hSmooth L P A H)
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A H).isSymmetric

theorem complexFibreIntegratedResolventEigenspace_finiteDimensional
    (μ : ℂ) (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (complexFibreIntegratedWeakResolvent_isCompactOperator C σ hSmooth L P A H) μ hμ

theorem complexFibreIntegratedResolventEigenspace_zero :
    complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H 0 = ⊥ := by
  rw [complexFibreIntegratedResolventEigenspace, Module.End.eigenspace_zero]
  exact LinearMap.ker_eq_bot.mpr
    (complexFibreIntegratedWeakResolvent_injective C σ hSmooth L P A H)

theorem complexFibreIntegratedResolventEigenvalue_ne_zero {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : μ ≠ 0 := by
  rintro rfl
  exact hμ (complexFibreIntegratedResolventEigenspace_zero C σ hSmooth L P A H)

theorem complexFibreIntegratedResolventEigenvalue_real {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : (μ.re : ℂ) = μ :=
  Complex.conj_eq_iff_re.mp
    ((complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P A H).isSymmetric.conj_eigenvalue_eq_self hμ)

theorem complexFibreIntegratedResolventEigenvalue_pos {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : 0 < μ.re := by
  have hreal := complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H hμ
  have hnonneg : 0 ≤ μ.re := eigenvalue_nonneg_of_nonneg
    (hreal.symm ▸ hμ)
    (complexFibreIntegratedWeakResolvent_isPositive C σ hSmooth L P A H).re_inner_nonneg_right
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply complexFibreIntegratedResolventEigenvalue_ne_zero C σ hSmooth L P A H hμ
  rw [← hreal, ← hzero]
  simp

theorem complexFibreIntegratedResolventEigenvalue_le_one {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : μ.re ≤ 1 := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hbound := complexFibreIntegratedWeakResolvent_norm_le C σ hSmooth L P A H v
  have hreal := complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H hμ
  have hpos := complexFibreIntegratedResolventEigenvalue_pos C σ hSmooth L P A H hμ
  rw [show R v = μ • v from Module.End.mem_eigenspace_iff.mp hv,
    norm_smul, ← hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hbound
  nlinarith [norm_pos_iff.mpr hv0]

end ArithCoh.Archimedean
