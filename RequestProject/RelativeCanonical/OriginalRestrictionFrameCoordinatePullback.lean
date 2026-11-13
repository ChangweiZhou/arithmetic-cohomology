import RequestProject.RelativeCanonical.OriginalRestrictionFramePullback

/-! Actual scalar pullback of the original section coordinates, with the
restriction and pullback-composition normalizations retained literally. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {M : Y.Modules} {U : Y.Opens}

/-- Sectionwise evaluation of an arbitrary original chart projection. -/
theorem pullbackRestrictedProjection_unit_app (a : X ⟶ U.toScheme)
    (q : M.restrict U.ι ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (W : Y.Opens) (s : Γ(M, W)) :
    (pullbackRestrictedProjection U a M q).app ((a ≫ U.ι) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ U.ι)).unit.app M).app W s) =
    a.app (U.ι ⁻¹ᵁ W)
      (q.app (U.ι ⁻¹ᵁ W)
        (M.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) := by
  exact congrArg (fun z => z.app W s) (pullbackRestrictedProjection_unit U a M q)

/-- Applying the actual open-immersion section map to the original over-site
coordinates gives the actual restricted-frame coordinate. -/
theorem restrictionFrame_coordinate_app {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (W : Y.Opens) (hW : W ≤ U) (s : Γ(M, W)) (j : Fin n) :
    U.ι.app W ((moduleRankFrameOfRestrictionIso t).e W hW s j) =
      (t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j).app (U.ι ⁻¹ᵁ W)
        (M.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s) := by
  rw [moduleRankFrameOfRestrictionIso_coordinate]
  let O : Over U := Over.mk (homOfLE hW)
  let c := (U.overEquivalence.unitIso.hom.app O).left
  let d := (U.overEquivalence.unitIso.inv.app O).left
  have hd : d = homOfLE (U.ι.image_preimage_le W) := Subsingleton.elim _ _
  change (Y.presheaf.map d.op)
      ((Y.presheaf.map c.op)
        ((t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j).app (U.ι ⁻¹ᵁ W)
          (M.presheaf.map d.op s))) = _
  change (Y.presheaf.map c.op ≫ Y.presheaf.map d.op)
      ((t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j).app (U.ι ⁻¹ᵁ W)
        (M.presheaf.map d.op s)) = _
  rw [← CategoryTheory.Functor.map_comp]
  have hcd : c.op ≫ d.op = 𝟙 _ := Subsingleton.elim _ _
  rw [hcd, CategoryTheory.Functor.map_id, hd]
  rfl

/-- Pullback of the actual restriction frame through its actual chart map. -/
def originalRestrictionPullbackFrame (a : X ⟶ U.toScheme) {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    (Scheme.Modules.pullback (a ≫ U.ι)).obj M ≅
      SheafOfModules.free (R := X.ringCatSheaf) (Fin n) :=
  (Scheme.Modules.pullbackComp a U.ι).symm.app M ≪≫
    (Scheme.Modules.pullback a).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫ t) ≪≫
    SheafOfModules.pullbackObjFreeIso a.toRingCatSheafHom (Fin n)

theorem originalRestrictionPullbackFrame_projection (a : X ⟶ U.toScheme) {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (j : Fin n) :
    (originalRestrictionPullbackFrame a t).hom ≫ freeSheafProjection X.ringCatSheaf n j =
      pullbackRestrictedProjection U a M
        (t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j) := by
  simp only [originalRestrictionPullbackFrame, pullbackRestrictedProjection,
    Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
  rw [pullbackObjFreeIso_projection]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- Each coordinate of the pulled-back original frame is the actual
section-ring pullback of its original `ModuleRankFrameOn` coordinate. -/
theorem originalRestrictionPullbackFrame_coordinate_unit
    (a : X ⟶ U.toScheme) {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (W : Y.Opens) (hW : W ≤ U) (s : Γ(M, W)) (j : Fin n) :
    ((originalRestrictionPullbackFrame a t).hom ≫
      freeSheafProjection X.ringCatSheaf n j).app ((a ≫ U.ι) ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ U.ι)).unit.app M).app W s) =
      (a ≫ U.ι).app W ((moduleRankFrameOfRestrictionIso t).e W hW s j) := by
  rw [originalRestrictionPullbackFrame_projection]
  have hu := pullbackRestrictedProjection_unit_app a
    (t.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n j) W s
  rw [← restrictionFrame_coordinate_app t W hW s j] at hu
  exact hu

end ArithCoh.RelativeCanonical
