/-
Copyright (c) 2026 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in upstream/Mathlib-LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta, Thomas Browning

Modified for RequestProject on 2026-10-08: extract the compact-identity and
finite-dimensional eigenspace proofs, spelling out the restriction using the
Lean 4.28 API. All mathematical hypotheses are retained.
Upstream Mathlib: c55e6e786f49471c72fbddbec5415808896aec1e.
Sources: Analysis/Normed/Operator/Compact/{Basic,FiniteDimension}.lean;
Analysis/InnerProductSpace/Spectrum.lean (Heather Macbeth, 2021).
-/
module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactClosedRange
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

/-- The identity on a locally compact topological additive group is compact. -/
lemma isCompactOperator_id {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [LocallyCompactSpace E] :
    IsCompactOperator (id : E → E) :=
  exists_compact_mem_nhds 0

/-- A continuous linear map with locally compact codomain is compact. -/
theorem isCompactOperator_of_locallyCompactSpace_dom
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [LocallyCompactSpace F]
    (T : E →L[𝕜] F) : IsCompactOperator T :=
  (isCompactOperator_id.comp_clm T :)

/-- Compactness of the identity forces finite dimension. -/
lemma FiniteDimensional.of_isCompactOperator_id
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : IsCompactOperator (id : E → E)) : FiniteDimensional 𝕜 E := by
  obtain ⟨S, hS, hS0⟩ := h
  haveI : LocallyCompactSpace E := hS.locallyCompactSpace_of_mem_nhds_of_addGroup hS0
  exact FiniteDimensional.of_locallyCompactSpace 𝕜

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Every nonzero eigenspace of a compact Hilbert-space operator is finite dimensional. -/
theorem ContinuousLinearMap.finite_dimensional_eigenspace {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) (μ : 𝕜) (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (Module.End.eigenspace T.toLinearMap μ) := by
  let S := Module.End.eigenspace T.toLinearMap μ
  have heig {x : E} (hx : x ∈ S) : T x = μ • x :=
    Module.End.mem_eigenspace_iff.mp hx
  have hS : IsClosed (S : Set E) := by
    have hker : S = LinearMap.ker (T - μ • 1 : E →L[𝕜] E).toLinearMap := by
      ext x
      simp [S, Module.End.mem_eigenspace_iff, LinearMap.mem_ker,
        ContinuousLinearMap.one_def, sub_eq_zero]
    rw [hker]
    exact (T - μ • 1).isClosed_ker
  have hinv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rw [heig hx]
    exact S.smul_mem μ hx
  have hc : IsCompactOperator (T.toLinearMap.restrict hinv) := hT.restrict hinv hS
  have hid : IsCompactOperator (id : S → S) := by
    convert hc.smul μ⁻¹ using 1
    funext x
    apply Subtype.ext
    change (x : E) = μ⁻¹ • T (x : E)
    rw [heig x.property, inv_smul_smul₀ hμ]
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) hid

/-- The kernel of one minus a compact operator is finite dimensional. -/
theorem IsCompactOperator.finiteDimensional_ker_one_sub {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) := by
  rw [ContinuousLinearMap.ker_one_sub_eq_eigenspace]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hK 1 one_ne_zero

