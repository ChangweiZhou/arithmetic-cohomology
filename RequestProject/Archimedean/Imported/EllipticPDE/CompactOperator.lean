/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

/- Modified for RequestProject 2026-10-08: split the already compiled
closed-range component and finite-dimensional compatibility layer into local imports.
Original SHA ae5e3390b889404f64f1a308f4934c72c60556d9.
See upstream/CompactOperator.lean.txt and upstream/LICENSE. -/
module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactCokernel
public import RequestProject.Archimedean.Imported.EllipticPDE.BanachFredholmAlternative

@[expose] public noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace
section RieszTheory
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `1 - K` is injective for a compact operator `K`, it is bijective (Fredholm alternative at
the eigenvalue `1`). -/
theorem IsCompactOperator.bijective_one_sub_of_ker_eq_bot [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) (h : LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap = ⊥) :
    Function.Bijective (1 - K : E →L[𝕜] E) := by
  rcases hK.hasEigenvalue_or_mem_resolventSet (μ := (1 : 𝕜)) one_ne_zero with he | hr
  · exact absurd ((ContinuousLinearMap.ker_one_sub_eq_eigenspace K).symm.trans h)
      (show Module.End.eigenspace K.toLinearMap 1 ≠ ⊥ from he)
  · rw [spectrum.mem_resolventSet_iff, map_one] at hr
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hr

/-- **Index inequality, surjectivity form.** For a compact operator `K`, every injective linear
map `Λ : ker(1 - K) → ker(1 - K†)` is surjective. Otherwise `1 - (K + Φ)`, with the finite-rank
perturbation `Φ = ι ∘ Λ ∘ P`, would be injective but miss a point of `ker(1 - K†)` (Brezis
Theorem 6.6 adapted to the Hilbert setting). -/
theorem IsCompactOperator.surjective_of_injective_ker_one_sub [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K)
    (Λ : LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap →ₗ[𝕜]
      LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap)
    (hΛ : Function.Injective Λ) : Function.Surjective Λ := by
  have := hK.finiteDimensional_ker_one_sub
  have := hK.adjoint.finiteDimensional_ker_one_sub
  revert Λ
  set N := LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap
  set N' := LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap
  intro Λ hΛ
  set Φ : E →L[𝕜] E := N'.subtypeL.comp
    ((LinearMap.toContinuousLinearMap Λ).comp N.orthogonalProjection)
  have hΦc : IsCompactOperator Φ :=
    (isCompactOperator_of_locallyCompactSpace_dom
      ((LinearMap.toContinuousLinearMap Λ).comp N.orthogonalProjection)).clm_comp N'.subtypeL
  have hΦ : ∀ u, (1 - (K + Φ) : E →L[𝕜] E) u = (1 - K : E →L[𝕜] E) u - Φ u := fun u => by
    simp [sub_sub]
  have hΦu : ∀ u, Φ u = (Λ (N.orthogonalProjection u) : E) := fun _ => rfl
  have hkey : ∀ u, (1 - K : E →L[𝕜] E) u ∈ N' → (1 - K : E →L[𝕜] E) u = 0 := fun u hu =>
    (1 - K).apply_eq_zero_of_apply_mem_ker_adjoint (by rwa [ContinuousLinearMap.adjoint_one_sub])
  have hinj : LinearMap.ker (1 - (K + Φ) : E →L[𝕜] E).toLinearMap = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have h1 : (1 - K : E →L[𝕜] E) u = Φ u := by
      have := LinearMap.mem_ker.mp hu
      rwa [ContinuousLinearMap.coe_coe, hΦ, sub_eq_zero] at this
    have h0 : (1 - K : E →L[𝕜] E) u = 0 := hkey u (h1 ▸ (Λ (N.orthogonalProjection u)).2)
    have hP : N.orthogonalProjection u = 0 := hΛ (by
      rw [map_zero]
      exact Subtype.ext ((hΦu u).symm.trans (h1.symm.trans h0)))
    exact (Submodule.mem_bot 𝕜).mp ((Submodule.orthogonal_disjoint N).le_bot
      ⟨LinearMap.mem_ker.mpr h0, Submodule.orthogonalProjection_eq_zero_iff.mp hP⟩)
  intro y
  obtain ⟨u, hu⟩ := (hK.add hΦc).bijective_one_sub_of_ker_eq_bot hinj |>.2 (y : E)
  have h1 : (1 - K : E →L[𝕜] E) u = (y : E) + Φ u := by
    rw [hΦ] at hu
    rw [← hu]
    abel
  have h0 := hkey u (h1 ▸ N'.add_mem y.2 (Λ (N.orthogonalProjection u)).2)
  rw [h0, hΦu] at h1
  exact ⟨-(N.orthogonalProjection u), Subtype.ext (by
    simpa using neg_eq_of_add_eq_zero_left h1.symm)⟩

/-- **One inequality of the index theorem**: `dim ker(1 - K†) ≤ dim ker(1 - K)` for a compact
operator `K`. -/
theorem IsCompactOperator.finrank_ker_one_sub_adjoint_le [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    Module.finrank 𝕜 (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap)
      ≤ Module.finrank 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) := by
  set N := LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap
  set N' := LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap
  have := hK.finiteDimensional_ker_one_sub
  have := hK.adjoint.finiteDimensional_ker_one_sub
  by_contra hcon
  obtain ⟨f, hf⟩ := (Module.le_rank_iff_exists_linearMap (R := 𝕜) (M := N')).mp
    (show (Module.finrank 𝕜 N : Cardinal) ≤ Module.rank 𝕜 N' by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (not_le.mp hcon).le)
  let e := (Module.finBasis 𝕜 N).equivFun
  let Λ : N →ₗ[𝕜] N' := f.comp e.toLinearMap
  have hΛ : Function.Injective Λ := hf.comp e.injective
  have := LinearMap.finrank_range_le Λ
  rw [LinearMap.range_eq_top.mpr (hK.surjective_of_injective_ker_one_sub Λ hΛ), finrank_top]
    at this
  exact hcon this

/-- **`dim ker(1 - K) = dim ker(1 - K†)`** for a compact operator on a Hilbert space (the
abstract form of Evans §6.2.3, Theorem 4(ii)): the index of `1 - K` is zero. -/
theorem IsCompactOperator.finrank_ker_one_sub_adjoint_eq [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    Module.finrank 𝕜 (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap)
      = Module.finrank 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) := by
  refine le_antisymm hK.finrank_ker_one_sub_adjoint_le ?_
  have h := hK.adjoint.finrank_ker_one_sub_adjoint_le
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

/-- The adjoint of (the underlying map of) a continuous linear equivalence is bijective: it is
the star of a unit. -/
lemma ContinuousLinearMap.bijective_adjoint_of_equiv [CompleteSpace E] (e : E ≃L[𝕜] E) :
    Function.Bijective (ContinuousLinearMap.adjoint (e : E →L[𝕜] E)) := by
  have h := (ContinuousLinearMap.isUnit_iff_bijective.2
    (show Function.Bijective (e : E →L[𝕜] E) from e.bijective)).star
  rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.isUnit_iff_bijective] at h

/-- If `A = e ∘ (1 - K)` for an equivalence `e`, then `ker A†` has the same dimension as
`ker (1 - K†)`: `ker A† = (e†)⁻¹ ker (1 - K†)`. -/
lemma ContinuousLinearMap.finrank_ker_adjoint_of_eq_comp_equiv [CompleteSpace E]
    {K A : E →L[𝕜] E} (e : E ≃L[𝕜] E) (hA : A = (e : E →L[𝕜] E).comp (1 - K)) :
    Module.finrank 𝕜 (LinearMap.ker (ContinuousLinearMap.adjoint A).toLinearMap)
      = Module.finrank 𝕜
          (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap) := by
  let T : E ≃ₗ[𝕜] E := LinearEquiv.ofBijective
    (ContinuousLinearMap.adjoint (e : E →L[𝕜] E)).toLinearMap
    (ContinuousLinearMap.bijective_adjoint_of_equiv e)
  have hker : LinearMap.ker (ContinuousLinearMap.adjoint A).toLinearMap
      = (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap).map
        (T.symm : E →ₗ[𝕜] E) := by
    rw [← Submodule.comap_equiv_eq_map_symm]
    ext x
    simp [LinearMap.mem_ker, hA, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.one_def, T]
  rw [hker, LinearEquiv.finrank_map_eq]

/-- **Fredholm alternative** (Evans Appendix D Theorem 5, Guo Theorem VII.4.4) for a compact
operator `K` on a Hilbert space: the kernel of `1 - K` is finite dimensional, the range of
`1 - K` is closed and is the orthogonal complement of the kernel of `1 - K†`, `1 - K` is
injective exactly when it is surjective, and the kernels of `1 - K` and `1 - K†` have the same
dimension. -/
theorem IsCompactOperator.fredholm_alternative [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    FiniteDimensional 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) ∧
    IsClosed (Set.range (1 - K : E →L[𝕜] E)) ∧
    LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap
      = (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap)ᗮ ∧
    (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap = ⊥ ↔
      LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap = ⊤) ∧
    Module.finrank 𝕜
        (LinearMap.ker (1 - ContinuousLinearMap.adjoint K : E →L[𝕜] E).toLinearMap)
      = Module.finrank 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) := by
  have hrange := (1 - K).range_eq_orthogonal_ker_adjoint hK.isClosed_range_one_sub
  rw [ContinuousLinearMap.adjoint_one_sub] at hrange
  have hrank := hK.finrank_ker_one_sub_adjoint_eq
  refine ⟨hK.finiteDimensional_ker_one_sub, hK.isClosed_range_one_sub, hrange,
    ⟨fun hker => LinearMap.range_eq_top.mpr (hK.bijective_one_sub_of_ker_eq_bot hker).2,
      fun hran => ?_⟩, hrank⟩
  have := hK.finiteDimensional_ker_one_sub
  rw [hran, eq_comm, Submodule.orthogonal_eq_top_iff] at hrange
  rw [hrange, finrank_bot] at hrank
  exact Submodule.finrank_eq_zero.mp hrank.symm

/-- For a compact operator `K` and a nonzero scalar `c` such that `c⁻¹` is not an eigenvalue of
`K`, the operator `1 - c K` is bijective. -/
theorem IsCompactOperator.bijective_one_sub_smul [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) {c : 𝕜} (hc : c ≠ 0)
    (h : ¬ Module.End.HasEigenvalue (K : Module.End 𝕜 E) c⁻¹) :
    Function.Bijective (1 - c • K : E →L[𝕜] E) := by
  rcases hK.hasEigenvalue_or_mem_resolventSet (μ := c⁻¹) (inv_ne_zero hc) with he | hr
  · exact absurd he h
  · have hunit := spectrum.mem_resolventSet_iff.mp hr
    have hfac : (1 - c • K : E →L[𝕜] E)
        = algebraMap 𝕜 (E →L[𝕜] E) c * (algebraMap 𝕜 (E →L[𝕜] E) c⁻¹ - K) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hc, map_one, ← Algebra.smul_def]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp (hfac ▸
      ((isUnit_iff_ne_zero.mpr hc).map (algebraMap 𝕜 (E →L[𝕜] E))).mul hunit)

/-- **Fredholm dichotomy** (Evans Appendix D Theorem 5, the remark following it; Guo Theorem
VII.4.4): either `(1 - K) u = h` has exactly one solution for every `h`, or the homogeneous
equation has a nonzero solution. -/
theorem IsCompactOperator.fredholm_dichotomy [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    (∀ h : E, ∃! u : E, (1 - K : E →L[𝕜] E) u = h)
      ∨ ∃ u : E, u ≠ 0 ∧ (1 - K : E →L[𝕜] E) u = 0 := by
  by_cases hker : LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap = ⊥
  · exact .inl (hK.bijective_one_sub_of_ker_eq_bot hker).existsUnique
  · obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact .inr ⟨u, hne, hu⟩

end RieszTheory

namespace EllipticPdes.Sobolev

section RieszTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {K : E →L[ℝ] E}

/-- **Fredholm alternative** (Evans Appendix D Theorem 5, Guo Theorem VII.4.4) for a compact
operator `K` on a real Hilbert space: the kernel of `1 - K` is finite dimensional, the range of
`1 - K` is closed and is the orthogonal complement of the kernel of `1 - K†`, `1 - K` is
injective exactly when it is surjective, and the kernels of `1 - K` and `1 - K†` have the same
dimension. -/
theorem fredholm_alternative_compact (hK : IsCompactOperator K) :
    FiniteDimensional ℝ (LinearMap.ker ((1 - K : E →L[ℝ] E)).toLinearMap) ∧
    IsClosed (Set.range (1 - K : E →L[ℝ] E)) ∧
    LinearMap.range ((1 - K : E →L[ℝ] E)).toLinearMap
      = (LinearMap.ker ((1 - ContinuousLinearMap.adjoint K : E →L[ℝ] E)).toLinearMap)ᗮ ∧
    (LinearMap.ker ((1 - K : E →L[ℝ] E)).toLinearMap = ⊥ ↔
      LinearMap.range ((1 - K : E →L[ℝ] E)).toLinearMap = ⊤) ∧
    Module.finrank ℝ
        (LinearMap.ker ((1 - ContinuousLinearMap.adjoint K : E →L[ℝ] E)).toLinearMap)
      = Module.finrank ℝ (LinearMap.ker ((1 - K : E →L[ℝ] E)).toLinearMap) :=
  hK.fredholm_alternative

/-- **Fredholm dichotomy** (Evans Appendix D Theorem 5, the remark following it; Guo Theorem
VII.4.4): either `(1 - K) u = h` has exactly one solution for every `h`, or the homogeneous
equation has a nonzero solution. -/
theorem fredholm_dichotomy_compact (hK : IsCompactOperator K) :
    (∀ h : E, ∃! u : E, (1 - K : E →L[ℝ] E) u = h)
      ∨ ∃ u : E, u ≠ 0 ∧ (1 - K : E →L[ℝ] E) u = 0 :=
  hK.fredholm_dichotomy

end RieszTheory

end EllipticPdes.Sobolev

/-- The actual cokernel and kernel of one minus a compact Hilbert operator
have the same finite dimension. -/
theorem IsCompactOperator.finrank_coker_one_sub_eq_ker
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    Module.finrank 𝕜 (E ⧸ LinearMap.range (1 - K : E →L[𝕜] E).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap) := by
  rw [hK.finrank_coker_one_sub_eq_adjoint_ker, hK.finrank_ker_one_sub_adjoint_eq]

