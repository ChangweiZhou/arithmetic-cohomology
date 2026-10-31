import RequestProject.Deligne.A06T3H0
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.RelativeCanonical.LocalLineFramesCore

/-!
# A06 T3c: target 3 (3a), its exact statement, and its reduction to a surjective trace

* **`H1OmegaDualTarget C`** (definition, not assumed anywhere): if `H¹(X, 𝒪)` is torsion-free over
  `𝓞_K`, then `H¹(X, ω) ≃ₗ[𝓞_K] Hom_{𝓞_K}(H⁰(X, 𝒪), 𝓞_K)` and `H¹(X, ω)` is torsion-free
  (`ω = omegaAdj C`, cohomology `HR (baseHom C.f)` as in FRR).
* `h1Omega_finite`: `H¹(X, ω)` is a finite `𝓞_K`-module.
* `h1Omega_isTorsionFree_of_equiv`: the torsion-free half follows from the isomorphism half.
* **`h1OmegaDual_iff_trace`** (`X` integral, generic fibre geometrically irreducible): the
  conclusion of target 3 holds **iff** `finrank_{𝓞_K} H¹(X, ω) = 1`, `H¹(X, ω)` is torsion-free and
  some `𝓞_K`-linear `t : H¹(X, ω) → 𝓞_K` is surjective. Uses `h0UnitDualEquiv` (`H⁰(𝒪)^∨ = 𝓞_K`).
* `h1OmegaDualTarget_of_trace`, `h1OmegaDualTarget_of_complexRank`: the target from those inputs
  (the rank read on `ℂ ⊗_{σ} H¹(X, ω)`, which FRR identifies with `H¹(X_σ, ω)` by
  `arithmeticPointH1`). These are reductions; the inputs are the open content (see the handoff).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.RelativeCanonical
namespace ArithCoh.Deligne.A06.T3

variable {K : Type} [Field K] [NumberField K]

/-- **Target 3, version (3a)**: if `H¹(X, 𝒪)` is torsion-free over `𝓞_K`, then
`H¹(X, ω) ≅ Hom_{𝓞_K}(H⁰(X, 𝒪), 𝓞_K)` and `H¹(X, ω)` is torsion-free (`ω = omegaAdj C`). -/
def H1OmegaDualTarget (C : LCIProjectiveFlatRelativeCurve K) : Prop :=
  Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 1) →
    Nonempty (HR (baseHom C.f) (omegaAdj C) 1 ≃ₗ[𝓞 K]
        Module.Dual (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0)) ∧
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1)

variable (C : LCIProjectiveFlatRelativeCurve K)

/-- `H¹(X, ω)` is a finite `𝓞_K`-module. -/
theorem h1Omega_finite : Module.Finite (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) :=
  ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C.toProjectiveFlatRelativeCurve
    (omegaAdj C) (ArithCoh.SerreLambda.localFrames_of_locallyRankOne _ (omegaAdj_locallyRankOne C)) 1

/-- The torsion-free half of the target follows from the isomorphism half. -/
theorem h1Omega_isTorsionFree_of_equiv
    (e : HR (baseHom C.f) (omegaAdj C) 1 ≃ₗ[𝓞 K]
      Module.Dual (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0)) :
    Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) :=
  isTorsionFree_of_equiv_dual e

variable [IsIntegral C.X]
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

include hGI in
/-- **The conclusion of target 3 is equivalent to the existence of a surjective trace on a
torsion-free rank-one `H¹(X, ω)`.** -/
theorem h1OmegaDual_iff_trace :
    (Nonempty (HR (baseHom C.f) (omegaAdj C) 1 ≃ₗ[𝓞 K]
        Module.Dual (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0)) ∧
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1)) ↔
    (Module.finrank (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) = 1 ∧
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
      ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t) := by
  have eD := dualEquivOfEquivSelf (h0UnitEquiv C.toProjectiveFlatRelativeCurve hGI)
  constructor
  · rintro ⟨⟨e⟩, htf⟩
    let e' := e.trans eD
    exact ⟨by rw [e'.finrank_eq, Module.finrank_self], htf, e'.toLinearMap, e'.surjective⟩
  · rintro ⟨h1, htf, t, ht⟩
    haveI := h1Omega_finite C
    have hb := bijective_of_surjective_of_finrank_eq_one h1 t ht
    exact ⟨⟨(LinearEquiv.ofBijective t hb).trans eD.symm⟩, htf⟩

include hGI in
/-- **Target 3 from its one missing input**: a rank-one torsion-free `H¹(X, ω)` with a surjective
trace. -/
theorem h1OmegaDualTarget_of_trace
    (htr : Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 1) →
      Module.finrank (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) = 1 ∧
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
      ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t) :
    H1OmegaDualTarget C :=
  fun h => (h1OmegaDual_iff_trace C hGI).mpr (htr h)

include hGI in
/-- The same with the rank read over `ℂ` through an embedding `σ`. -/
theorem h1OmegaDualTarget_of_complexRank (σ : K →+* ℂ)
    (htr : letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra;
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 1) →
      Module.finrank ℂ (ℂ ⊗[𝓞 K] HR (baseHom C.f) (omegaAdj C) 1) = 1 ∧
      Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) (omegaAdj C) 1) ∧
      ∃ t : HR (baseHom C.f) (omegaAdj C) 1 →ₗ[𝓞 K] 𝓞 K, Function.Surjective t) :
    H1OmegaDualTarget C := by
  refine h1OmegaDualTarget_of_trace C hGI fun h => ?_
  obtain ⟨h1, htf, ht⟩ := htr h
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  have hinj : Function.Injective (algebraMap (𝓞 K) ℂ) :=
    σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  exact ⟨(finrank_tensor_eq hinj _).symm.trans h1, htf, ht⟩

end ArithCoh.Deligne.A06.T3
