import Mathlib.AlgebraicGeometry.Modules.Tilde
import RequestProject.RelativeCanonical.OriginalFreeFrameProjectionNaturality

/-! Normalize the actual affine free-sheaf comparison on its generators
and coordinate projections. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.RelativeCanonical

variable (R : CommRingCat.{0})

/-- The actual `tildeFinsupp` comparison takes the actual single-summand
inclusion to the corresponding free-sheaf inclusion. -/
@[reassoc]
theorem tildeFinsupp_lsingle (ι : Type) (i : ι) :
    (tilde.functor R).map
      (ModuleCat.ofHom (Finsupp.lsingle i : R →ₗ[R] (ι →₀ R))) ≫
        (tildeFinsupp (R := R) ι).hom = SheafOfModules.ιFree i := by
  let H : IsColimit ((tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R ι)) :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R ι)
  let e : (Discrete.functor fun _ : ι => ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor fun _ : ι => SheafOfModules.unit (Spec R).ringCatSheaf :=
    Discrete.natIso (fun _ => tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm _).symm H)
    (coproductIsCoproduct (fun _ : ι => SheafOfModules.unit (Spec R).ringCatSheaf))
    (Discrete.mk i)
  simpa only [tildeFinsupp, H, e, ModuleCat.finsuppCocone, tildeSelf,
    SheafOfModules.ιFree, Discrete.natIso, Iso.refl_inv, Category.id_comp] using h

@[reassoc]
theorem ιFree_tildeFinsupp_inv (ι : Type) (i : ι) :
    SheafOfModules.ιFree i ≫ (tildeFinsupp (R := R) ι).inv =
      (tilde.functor R).map
        (ModuleCat.ofHom (Finsupp.lsingle i : R →ₗ[R] (ι →₀ R))) := by
  rw [← tildeFinsupp_lsingle R ι i]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The actual affine comparison takes each original categorical
projection to the corresponding `Finsupp` coefficient map. -/
theorem tildeFinsupp_projection (n : ℕ) (j : Fin n) :
    (tildeFinsupp (R := R) (Fin n)).hom ≫
      freeSheafProjection (Spec R).ringCatSheaf n j =
    (tilde.functor R).map
      (ModuleCat.ofHom (Finsupp.lapply j : (Fin n →₀ R) →ₗ[R] R)) ≫
        (tildeSelf (R := R)).hom := by
  apply (cancel_epi (tildeFinsupp (R := R) (Fin n)).inv).1
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := (Spec R).ringCatSheaf) (Fin n))
  intro i
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change SheafOfModules.ιFree i ≫ freeSheafProjection (Spec R).ringCatSheaf n j =
    SheafOfModules.ιFree i ≫ (tildeFinsupp (R := R) (Fin n)).inv ≫
      (tilde.functor R).map
        (ModuleCat.ofHom (Finsupp.lapply j : (Fin n →₀ R) →ₗ[R] R)) ≫
      (tildeSelf (R := R)).hom
  rw [ιFree_tildeFinsupp_inv_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  have h :
      ModuleCat.ofHom (Finsupp.lsingle i : R →ₗ[R] (Fin n →₀ R)) ≫
        ModuleCat.ofHom (Finsupp.lapply j : (Fin n →₀ R) →ₗ[R] R) =
      if i = j then 𝟙 (ModuleCat.of R R) else 0 := by
    ext x
    by_cases hij : i = j <;> simp [hij]
  rw [h, ιFree_freeSheafProjection]
  by_cases hij : i = j <;>
    simp [hij, tildeSelf, CategoryTheory.Functor.map_id]
  rfl

/-- The tilde adjunction unit on a scalar is the canonical affine
structure-sheaf section used by `ΓSpecIso`. -/
theorem tilde_toOpen_self_top (x : R) :
    (tilde.toOpen (ModuleCat.of R R) ⊤) x = (Scheme.ΓSpecIso R).inv x := rfl

end ArithCoh.RelativeCanonical
