import RequestProject.Archimedean.OriginalAffineIdealUnitNormalization
import RequestProject.Archimedean.AffineTildePullbackScalarCoordinate

/-! SOURCE ONLY / UNCOMPILED.
The original ideal affine comparison is normalized as a SHEAF morphism,
not only on global generators. Consequently its restriction to the actual
atlas/projective common open retains the genuine ideal inclusion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

private theorem originalAffineSections_naturality
    {Y : Scheme.{0}} {M N : Y.Modules} (q : M ⟶ N)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y,U))).map
        ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
          ((Scheme.Modules.restrictFunctor U.ι).map q)) ≫
      (originalAffineSectionsLinearIso N U hU).hom =
    (originalAffineSectionsLinearIso M U hU).hom ≫
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map q := by
  let f := hU.isoSpec.inv
  have ht : (⊤ : U.toScheme.Opens) = f ''ᵁ ⊤ := by simp [f]
  let e₁ := U.ι.opensFunctor.map (eqToHom ht)
  let e₂ := eqToHom U.ι_image_top.symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change N.presheaf.map e₂.op
      (N.presheaf.map e₁.op (q.app (U.ι ''ᵁ (f ''ᵁ ⊤)) s)) =
    q.app U (M.presheaf.map e₂.op (M.presheaf.map e₁.op s))
  have h₁ := congrArg (fun z => z s) (q.mapPresheaf.naturality e₁.op)
  have h₂ := congrArg (fun z => z (M.presheaf.map e₁.op s))
    (q.mapPresheaf.naturality e₂.op)
  exact (congrArg (N.presheaf.map e₂.op) h₁.symm).trans h₂.symm

/-- The literal original affine ideal comparison, followed by its genuine
inclusion, is the counit image of the actual kernel inclusion. This equality
holds as sheaf maps and hence on every common-refinement open. -/
theorem originalIdealAffineTildeIso_inclusion_counit
    {X Y : Scheme.{0}} (i : X ⟶ Y)
    [(immersionIdealSheaf i).IsQuasicoherent]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    (originalIdealAffineTildeIso i U hU).inv ≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).hom.app
        (immersionIdealSheaf i) ≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
        ((Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion i)) =
    (tilde.functor Γ(Y,U)).map
        (ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype) ≫
      (tilde.functor Γ(Y,U)).map
        (originalAffineSectionsLinearIso (SheafOfModules.unit Y.ringCatSheaf) U hU).inv ≫
      (Scheme.Modules.restrict (Scheme.Modules.restrict
        (SheafOfModules.unit Y.ringCatSheaf) U.ι) hU.isoSpec.inv).fromTildeΓ := by
  let I := immersionIdealSheaf i
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let F := (I.restrict U.ι).restrict hU.isoSpec.inv
  let G := (O.restrict U.ι).restrict hU.isoSpec.inv
  let r : F ⟶ G := (Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
    ((Scheme.Modules.restrictFunctor U.ι).map (immersionIdealInclusion i))
  let S := originalAffineSectionsLinearIso I U hU
  let S' := originalAffineSectionsLinearIso O U hU
  let J := originalIdealSectionsIso i U
  let e := S ≪≫ J
  let R := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I
  haveI := originalRestriction_isQuasicoherent I U.ι
  haveI := originalRestriction_isQuasicoherent (I.restrict U.ι) hU.isoSpec.inv
  haveI : F.IsQuasicoherent := inferInstance
  have he : e.inv ≫ (moduleSpecΓFunctor (R := Γ(Y,U))).map r =
      ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype ≫ S'.inv := by
    apply (cancel_mono S'.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [originalAffineSections_naturality (immersionIdealInclusion i) U hU]
    rw [← originalIdealSectionsIso_inclusion i U]
    simp only [e, S, J, Iso.trans_inv, Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have hR : (originalIdealAffineTildeIso i U hU).inv ≫ R.hom =
      (tilde.functor Γ(Y,U)).map e.inv ≫ F.fromTildeΓ := by
    change (R ≪≫ (asIso F.fromTildeΓ).symm ≪≫
      (tilde.functor Γ(Y,U)).mapIso e).inv ≫ R.hom = _
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, asIso_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (originalIdealAffineTildeIso i U hU).inv ≫ R.hom ≫ r =
    (tilde.functor Γ(Y,U)).map
      (ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype) ≫
      (tilde.functor Γ(Y,U)).map S'.inv ≫ G.fromTildeΓ
  have hn := Scheme.Modules.fromTildeΓNatTrans.naturality r
  change (tilde.functor Γ(Y,U)).map ((moduleSpecΓFunctor (R := Γ(Y,U))).map r) ≫
    G.fromTildeΓ = F.fromTildeΓ ≫ r at hn
  rw [← Category.assoc, hR, Category.assoc, ← hn]
  change (tilde.functor Γ(Y,U)).map e.inv ≫
      (tilde.functor Γ(Y,U)).map
        ((moduleSpecΓFunctor (R := Γ(Y,U))).map r) ≫ G.fromTildeΓ = _
  rw [← CategoryTheory.Functor.map_comp_assoc, he, CategoryTheory.Functor.map_comp]
  exact Category.assoc _ _ _

end ArithCoh.Faltings.RiemannRochConstruction
