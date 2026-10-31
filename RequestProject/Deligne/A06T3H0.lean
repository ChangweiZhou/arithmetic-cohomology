import RequestProject.Deligne.Noether.GenericSections
import RequestProject.DRR.Divisor.H0LinearSectionsCore
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Deligne.A06T3Lattice

/-!
# A06 T3b: `H⁰(X, 𝒪) = 𝓞_K` and `H⁰(X, 𝒪)^∨ = 𝓞_K`

For `C : ProjectiveFlatRelativeCurve K` with `C.X` integral and geometrically irreducible generic
fibre (FRR's `X.integral`, `X.geomIrred`):
* `global_finite`: `Γ(X, 𝒪_X)` is a finite `𝓞_K`-module (`Noether.global_finite`);
* `algebraMap_global_bijective`: `𝓞_K → Γ(X, 𝒪_X)` is bijective. `Noether.exists_injective_global_toFrac`
  embeds `Γ(X, 𝒪_X)` into `K` over `𝓞_K`; its image is integral, so lies in `𝓞_K`;
* **`h0UnitEquiv : H⁰(X, 𝒪) ≃ₗ[𝓞_K] 𝓞_K`** (via `DRR.Divisor.H0LinearEquiv`);
* **`h0UnitDualEquiv : Hom_{𝓞_K}(H⁰(X, 𝒪), 𝓞_K) ≃ₗ[𝓞_K] 𝓞_K`**.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.Archimedean
namespace ArithCoh.Deligne.A06.T3

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hGI : GeometricallyIrreducible (genericFibreMap C))

omit [IsIntegral C.X] in
theorem global_finite : Module.Finite (𝓞 K) (ΓR (baseHom C.f) ⊤) := by
  haveI := C.closed
  haveI := ArithCoh.Projective.structureMap_isProper (𝓞 K) C.dimension
  haveI : C.X.IsSeparated :=
    ⟨by rw [← terminal.comp_from (C.embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) C.dimension)]
        infer_instance⟩
  haveI : CompactSpace C.X :=
    QuasiCompact.compactSpace_of_compactSpace (C.embedding ≫ ArithCoh.Projective.structureMap _ _)
  obtain ⟨𝔘⟩ := Noether.exists_finiteAffineCover C.X
  have := Noether.global_finite C.embedding 𝔘
  rwa [C.overBase] at this

include hGI in
theorem algebraMap_global_bijective :
    Function.Bijective (algebraMap (𝓞 K) (ΓR (baseHom C.f) ⊤)) := by
  haveI : GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) := hGI
  haveI := global_finite C
  obtain ⟨ι, hι⟩ := Noether.exists_injective_global_toFrac (K := K) C.f
  refine ⟨fun a b hab => ?_, fun t => Noether.eq_algebraMap_of_finite_of_embedding ι hι t⟩
  have := congrArg ι hab
  rw [AlgHom.commutes, AlgHom.commutes] at this
  exact (IsFractionRing.injective (𝓞 K) K) this

/-- `Γ(X, 𝒪_X)` with its `𝓞_K`-module structure through `baseHom`, written as `ΓR`. -/
def unitSectionsEquiv :
    letI : Algebra (𝓞 K) Γ(C.X, ⊤) := (baseHom C.f).toAlgebra
    RestrictScalars (𝓞 K) Γ(C.X, ⊤) Γ(SheafOfModules.unit C.X.ringCatSheaf, ⊤) ≃ₗ[𝓞 K]
      ΓR (baseHom C.f) ⊤ :=
  letI : Algebra (𝓞 K) Γ(C.X, ⊤) := (baseHom C.f).toAlgebra
  { toFun := fun x => (RestrictScalars.addEquiv (𝓞 K) Γ(C.X, ⊤) _ x : Γ(C.X, ⊤))
    invFun := fun y => (RestrictScalars.addEquiv (𝓞 K) Γ(C.X, ⊤) _).symm (y : Γ(C.X, ⊤))
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      rw [RestrictScalars.addEquiv_map_smul]
      rw [RingHom.id_apply, Algebra.smul_def (A := ΓR (baseHom C.f) ⊤), Noether.algebraMap_ΓR_top]
      rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- **`H⁰(X, 𝒪_X) ≅ 𝓞_K`** (`X` integral, generic fibre geometrically irreducible). -/
def h0UnitEquiv : HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0 ≃ₗ[𝓞 K] 𝓞 K :=
  letI : Algebra (𝓞 K) Γ(C.X, ⊤) := (baseHom C.f).toAlgebra
  (DRR.Divisor.H0LinearEquiv (baseHom C.f) (fun _ => rfl) (SheafOfModules.unit C.X.ringCatSheaf)
    ≪≫ₗ unitSectionsEquiv C) ≪≫ₗ
    (LinearEquiv.ofBijective (Algebra.linearMap (𝓞 K) (ΓR (baseHom C.f) ⊤))
      (algebraMap_global_bijective C hGI)).symm

/-- **`Hom_{𝓞_K}(H⁰(X, 𝒪), 𝓞_K) ≅ 𝓞_K`**. -/
def h0UnitDualEquiv :
    Module.Dual (𝓞 K) (HR (baseHom C.f) (SheafOfModules.unit C.X.ringCatSheaf) 0) ≃ₗ[𝓞 K] 𝓞 K :=
  dualEquivOfEquivSelf (h0UnitEquiv C hGI)

end ArithCoh.Deligne.A06.T3
