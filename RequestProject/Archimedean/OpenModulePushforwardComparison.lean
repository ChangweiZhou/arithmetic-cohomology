module

public import RequestProject.ClosedImmersion.OpenRestriction

@[expose] public section

/-! Actual direct image commutes with open restriction. The proofs are adapted
from ClosedImmersion/RestrictionPushforward.lean at arithmetic-cohomology
commit 123b6877b7e473b8701d36c5a635819bbdf3ed4b, with distinct names and
ordinary default proof limits. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
namespace ArithCoh.Archimedean
variable {X Y : Scheme.{u}} (i : X ⟶ Y) (M : X.Modules) (U : Y.Opens)

/-- Open restriction/direct-image base change for the actual module sheaves. -/
def originalRestrictPushforwardIso :
    ((Scheme.Modules.pushforward i).obj M).restrict U.ι ≅
      (Scheme.Modules.pushforward (i ∣_ U)).obj (M.restrict (i ⁻¹ᵁ U).ι) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun V => ?_) ?_
  · let e := image_morphismRestrict_preimage i U V.unop
    refine ModuleCat.isoMk (M.presheaf.mapIso (eqToIso e).op) ?_
    intro r
    ext s
    change Γ(M, i ⁻¹ᵁ (U.ι ''ᵁ V.unop)) at s
    change ((i ⁻¹ᵁ U).ι.appIso ((i ∣_ U) ⁻¹ᵁ V.unop)).inv
        ((i ∣_ U).app V.unop r) • M.presheaf.map (eqToHom e).op s =
      M.presheaf.map (eqToHom e).op
        (i.app (U.ι ''ᵁ V.unop) ((U.ι.appIso V.unop).inv r) • s)
    simp only [Scheme.Opens.ι_appIso, Iso.refl_inv, CommRingCat.id_apply]
    have h := Scheme.Modules.map_smul M (eqToHom e) (i.app (U.ι ''ᵁ V.unop) r) s
    simpa only [morphismRestrict_app, CommRingCat.comp_apply] using h.symm
  · intro V W g
    ext s
    change Γ(M, i ⁻¹ᵁ (U.ι ''ᵁ V.unop)) at s
    let a := (Opens.map i.base).map (U.ι.opensFunctor.map g.unop)
    let b := (i ⁻¹ᵁ U).ι.opensFunctor.map ((Opens.map (i ∣_ U).base).map g.unop)
    change M.presheaf.map (eqToHom (image_morphismRestrict_preimage i U W.unop)).op
        (M.presheaf.map a.op s) =
      M.presheaf.map b.op
        (M.presheaf.map (eqToHom (image_morphismRestrict_preimage i U V.unop)).op s)
    simp only [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 1

/-- Direct image along an isomorphism equals restriction along its inverse. -/
def originalPushforwardIsoRestrict {A B : Scheme.{u}} (e : A ≅ B) (M : A.Modules) :
    (Scheme.Modules.pushforward e.hom).obj M ≅ M.restrict e.inv :=
  ((Scheme.Modules.restrictFunctorAdjCounitIso e.inv).app
    ((Scheme.Modules.pushforward e.hom).obj M)).symm ≪≫
  (Scheme.Modules.restrictFunctor e.inv).mapIso
    ((Scheme.Modules.pushforwardComp e.hom e.inv).app M ≪≫
      (Scheme.Modules.pushforwardCongr e.hom_inv_id).app M ≪≫
      (Scheme.Modules.pushforwardId A).app M)

/-- Transport actual direct image across a commuting square of scheme isomorphisms. -/
def originalRestrictPushforwardIsoSquare {A B C D : Scheme.{u}}
    (f : A ⟶ B) (g : C ⟶ D) (eA : A ≅ C) (eB : B ≅ D)
    (h : f ≫ eB.hom = eA.hom ≫ g) (M : A.Modules) :
    ((Scheme.Modules.pushforward f).obj M).restrict eB.inv ≅
      (Scheme.Modules.pushforward g).obj (M.restrict eA.inv) :=
  (originalPushforwardIsoRestrict eB ((Scheme.Modules.pushforward f).obj M)).symm ≪≫
  (Scheme.Modules.pushforwardComp f eB.hom).app M ≪≫
  (Scheme.Modules.pushforwardCongr h).app M ≪≫
  ((Scheme.Modules.pushforwardComp eA.hom g).app M).symm ≪≫
  (Scheme.Modules.pushforward g).mapIso (originalPushforwardIsoRestrict eA M)

end ArithCoh.Archimedean
