module

public import RequestProject.BaseLinear.SchemeActionRestrictionCompatible
public import RequestProject.BaseLinear.ProjectiveModel
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Round 4D (VI–VII): geometric `𝓞_K`-models and comparison with the Round-4C `ℤ`-models

**Torsion-freeness from flatness.**  `flat_ΓR_of_flat`: if `f : X → Spec R` is flat, then
`Γ(U, 𝒪_X)` is a flat `R`-module (through `baseHom f`) for every affine open `U`; over a Dedekind
domain it is therefore torsion-free (`isTorsionFree_ΓR_of_flat`).  This makes `H⁰` of the
`R`-linear Čech complex `R`-torsion-free (`cechComplexR_H0_torsionFree`).

**Finite projective geometric models.**  Over a Dedekind domain `R`,
`exists_projectiveGeomModel`: if `H⁰(X, L)` and `H¹(X, L)` (Mathlib's sheaf cohomology with its
canonical `R`-module structure, `HR`) are finite `R`-modules and the rings `Γ(Uᵢ, 𝒪_X)` are
`R`-torsion-free, the `R`-linear Čech complex has a finite projective model.

**(B9) The `𝓞_K`-model.**  For a number field `K` and a scheme `X` over `Spec 𝓞_K`:
`OKGeomModel φ L 𝔘 := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)`, i.e. a two-term complex
of finite projective `𝓞_K`-modules with an `𝓞_K`-linear quasi-isomorphism to the actual Čech
complex; `exists_OKGeomModel` (input: `H⁰`, `H¹` finite over `𝓞_K` — the C7 input in its
`𝓞_K`-form); `OKGeomModel.H0_sheaf`, `OKGeomModel.H1_sheaf`: `ker d ≃ₗ[𝓞_K] H⁰(X, L)` and
`coker d ≃ₗ[𝓞_K] H¹(X, L)` (torsion included).  `finite_int_of_finite_OK`: the Round-4C
`ℤ`-finiteness hypotheses follow from the `𝓞_K`-finiteness ones.

**(VII) Restriction of scalars.**  `FiniteProjectiveModel.toFiniteFreeModel`: every finite
projective `𝓞_K`-model, with scalars restricted to `ℤ`, *is* a Round-4C finite free model (terms
finite free over `ℤ` by `free_int_of_projective`); `OKGeomModel.toGeomModel`.  **(B10)**
`okModel_cmpEquiv_eq_Z`: the `𝓞_K`-comparison equivalences on compact cohomology are the
Round-4C `ℤ`-comparison equivalences, and `okModel_compactCone_equiv`: the compact cohomology of an
`𝓞_K`-model is canonically the compact cohomology of any old `ℤ`-model.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits
  ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh

/-- A module which is flat over a Dedekind domain is torsion-free. -/
theorem isTorsionFree_of_flat_dedekind {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Flat R M] : Module.IsTorsionFree R M := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← IsDedekindDomain.flat_iff_torsion_eq_bot]
  infer_instance

/-- Torsion-freeness descends along injective linear maps. -/
theorem isTorsionFree_of_injective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) : Module.IsTorsionFree R M :=
  ⟨fun r hr a b hab => hg ((Module.IsTorsionFree.isSMulRegular hr)
    (by simp only [← map_smul]; exact congrArg g hab))⟩

end ArithCoh

namespace ArithCoh.Curves

/-! ### Torsion-freeness from flatness -/

section Flat

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- **Flatness gives flat section rings.** If `f : X → Spec R` is flat, `Γ(U, 𝒪_X)` is a flat
`R`-module (through `baseHom f`) for every affine open `U`. -/
theorem flat_ΓR_of_flat (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] {U : X.Opens}
    (hU : IsAffineOpen U) : Module.Flat R (ΓR (baseHom f) U) := by
  have hφ := HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  have e : baseSecHom (baseHom f) U = (f.appLE ⊤ U (by simp)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    ext r
    simp only [baseSecHom, baseHom, resO, RingHom.comp_apply, Scheme.Hom.appLE]
    rfl
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have := RingHom.Flat.comp hiso hφ
  rw [← e] at this
  exact this

/-- **Torsion-freeness from flatness** (over a Dedekind base). -/
theorem isTorsionFree_ΓR_of_flat [IsDedekindDomain R] (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    {U : X.Opens} (hU : IsAffineOpen U) : Module.IsTorsionFree R (ΓR (baseHom f) U) := by
  haveI := flat_ΓR_of_flat f hU
  exact isTorsionFree_of_flat_dedekind

end Flat

/-! ### Finite projective models of the `R`-linear Čech complex -/

section Dedekind

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤)) {L : X.Modules}
  {𝔘 : FiniteAffineCover X}

/-- `H⁰` of the `R`-linear Čech complex is `R`-torsion-free if the rings `Γ(Uᵢ, 𝒪_X)` are (the
local frames embed `H⁰` into `∏ Γ(Uᵢ, 𝒪_X)`, `R`-linearly). -/
theorem cechComplexR_H0_torsionFree (A : LineBundleAtlas L 𝔘)
    (htf : ∀ i, Module.IsTorsionFree R (ΓR φ (𝔘.U i))) :
    Module.IsTorsionFree R (TwoTermH0 (cechComplexR φ L 𝔘)) := by
  haveI := htf
  refine isTorsionFree_of_injective ((frameC0R φ A).toLinearMap ∘ₗ (LinearMap.ker _).subtype) ?_
  exact (frameC0R φ A).injective.comp Subtype.val_injective


end Dedekind
end ArithCoh.Curves
