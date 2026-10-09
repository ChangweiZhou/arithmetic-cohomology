/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in upstream/Mathlib-LICENSE.
Authors: Heather Macbeth

Modified for RequestProject on 2026-10-09: extract only the compact
self-adjoint spectral theorem from Mathlib commit
c55e6e786f49471c72fbddbec5415808896aec1e, the pin used by EllipticPDE
ae5e3390b889404f64f1a308f4934c72c60556d9. The exact source is retained in
upstream/Mathlib_Spectrum_c55e6e786f49471c72fbddbec5415808896aec1e.lean.txt.
Specialize to complex Hilbert spaces, use the existing complex C*-algebra
spectral-radius theorem, the already ported Fredholm alternative, and the
Lean 4.28 explicit continuous restriction constructor. The already ported
nonzero-eigenspace finite-dimensional theorem is imported unchanged.
-/
module

public import RequestProject.Archimedean.Imported.EllipticPDE.BanachFredholmAlternative
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactFiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The compact self-adjoint spectral theorem on a complex Hilbert space

The conclusion is density of the span of the actual eigenspaces. No
finite-dimensionality assumption on the ambient Hilbert space is used.
-/

@[expose] public noncomputable section

open Module.End
open scoped NNReal ENNReal

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {T : E →L[ℂ] E}

/-- A compact self-adjoint complex operator with no nonzero eigenvalues is zero. -/
theorem eq_zero_of_forall_hasEigenvalue_eq_zero (hT : IsCompactOperator T)
    (hT' : T.IsSymmetric) :
    (∀ μ, HasEigenvalue T.toLinearMap μ → μ = 0) ↔ T = 0 := by
  constructor
  · intro h
    apply nnnorm_eq_zero.mp
    apply ENNReal.coe_eq_zero.mp
    rw [← hT'.isSelfAdjoint.spectralRadius_eq_nnnorm, spectralRadius]
    apply ENNReal.iSup_eq_zero.mpr
    intro μ
    apply ENNReal.iSup_eq_zero.mpr
    intro hμ
    have hzero : μ = 0 := by
      by_contra hn
      rcases hT.hasEigenvalue_or_mem_resolventSet hn with he | hr
      · exact hn (h μ he)
      · exact hμ hr
    simp [hzero]
  · rintro rfl μ hμ
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have h : μ • v = 0 := by
      simpa using (mem_eigenspace_iff.mp hv).symm
    exact (smul_eq_zero.mp h).resolve_right hv0

/-- The actual eigenspaces of a compact self-adjoint complex operator have
trivial orthogonal complement. -/
theorem orthogonalComplement_iSup_eigenspaces_eq_bot
    (hT : IsCompactOperator T) (hT' : T.IsSymmetric) :
    (⨆ μ, eigenspace T.toLinearMap μ)ᗮ = ⊥ := by
  let V : Submodule ℂ E := (⨆ μ, eigenspace T.toLinearMap μ)ᗮ
  let Sₗ : V →ₗ[ℂ] V :=
    T.toLinearMap.restrict hT'.orthogonalComplement_iSup_eigenspaces_invariant
  let S : V →L[ℂ] V := Sₗ.mkContinuous ‖T‖ (fun x => T.le_opNorm (x : E))
  have hS_compact : IsCompactOperator S :=
    hT.restrict' (fun _ hx => hT'.orthogonalComplement_iSup_eigenspaces_invariant hx)
  have hS_symm : S.IsSymmetric :=
    hT'.restrict_invariant hT'.orthogonalComplement_iSup_eigenspaces_invariant
  have hS (μ : ℂ) : eigenspace S.toLinearMap μ = ⊥ :=
    hT'.orthogonalComplement_iSup_eigenspaces μ
  have h : ∀ μ, HasEigenvalue S.toLinearMap μ → μ = 0 := by
    intro μ hμ
    exact False.elim (hμ (hS μ))
  have hzero : S = 0 := (eq_zero_of_forall_hasEigenvalue_eq_zero hS_compact hS_symm).mp h
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hxS : (⟨x, hx⟩ : V) ∈ eigenspace S.toLinearMap 0 := by
    rw [mem_eigenspace_iff, hzero]
    simp
  rw [hS 0] at hxS
  exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hxS)

/-- Equivalently, the span of the eigenspaces is dense in the original Hilbert space. -/
theorem topologicalClosure_iSup_eigenspaces_eq_top
    (hT : IsCompactOperator T) (hT' : T.IsSymmetric) :
    (⨆ μ, eigenspace T.toLinearMap μ).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    orthogonalComplement_iSup_eigenspaces_eq_bot hT hT', Submodule.bot_orthogonal_eq_top]

end ContinuousLinearMap
