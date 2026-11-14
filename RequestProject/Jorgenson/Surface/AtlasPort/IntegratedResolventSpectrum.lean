module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakResolvent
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

/-- The eigenspaces are subspaces of the original integrated Hilbert completion. -/
def complexFibreIntegratedResolventEigenspace (μ : ℂ) : Submodule ℂ E :=
  Module.End.eigenspace (R).toLinearMap μ

theorem complexFibreIntegratedResolventEigenspaces_orthogonalComplement_eq_bot :
    (⨆ μ, complexFibreIntegratedResolventEigenspace 𝔛 P A H μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (complexFibreIntegratedWeakResolvent_isCompactOperator 𝔛 P A H)
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H).isSymmetric

theorem complexFibreIntegratedResolventEigenspaces_dense :
    (⨆ μ, complexFibreIntegratedResolventEigenspace 𝔛 P A H μ).topologicalClosure =
      ⊤ :=
  ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top
    (complexFibreIntegratedWeakResolvent_isCompactOperator 𝔛 P A H)
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H).isSymmetric

theorem complexFibreIntegratedResolventEigenspace_finiteDimensional
    (μ : ℂ) (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (complexFibreIntegratedResolventEigenspace 𝔛 P A H μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (complexFibreIntegratedWeakResolvent_isCompactOperator 𝔛 P A H) μ hμ

theorem complexFibreIntegratedResolventEigenspace_zero :
    complexFibreIntegratedResolventEigenspace 𝔛 P A H 0 = ⊥ := by
  rw [complexFibreIntegratedResolventEigenspace, Module.End.eigenspace_zero]
  exact LinearMap.ker_eq_bot.mpr
    (complexFibreIntegratedWeakResolvent_injective 𝔛 P A H)

theorem complexFibreIntegratedResolventEigenvalue_ne_zero {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : μ ≠ 0 := by
  rintro rfl
  exact hμ (complexFibreIntegratedResolventEigenspace_zero 𝔛 P A H)

theorem complexFibreIntegratedResolventEigenvalue_real {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : (μ.re : ℂ) = μ :=
  Complex.conj_eq_iff_re.mp
    ((complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H).isSymmetric.conj_eigenvalue_eq_self hμ)

theorem complexFibreIntegratedResolventEigenvalue_pos {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : 0 < μ.re := by
  have hreal := complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H hμ
  have hnonneg : 0 ≤ μ.re := eigenvalue_nonneg_of_nonneg
    (hreal.symm ▸ hμ)
    (complexFibreIntegratedWeakResolvent_isPositive 𝔛 P A H).re_inner_nonneg_right
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply complexFibreIntegratedResolventEigenvalue_ne_zero 𝔛 P A H hμ
  rw [← hreal, ← hzero]
  simp

theorem complexFibreIntegratedResolventEigenvalue_le_one {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (R).toLinearMap μ) : μ.re ≤ 1 := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hbound := complexFibreIntegratedWeakResolvent_norm_le 𝔛 P A H v
  have hreal := complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H hμ
  have hpos := complexFibreIntegratedResolventEigenvalue_pos 𝔛 P A H hμ
  rw [show R v = μ • v from Module.End.mem_eigenspace_iff.mp hv,
    norm_smul, ← hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hbound
  nlinarith [norm_pos_iff.mpr hv0]

end ArithCoh.Archimedean.AtlasPort