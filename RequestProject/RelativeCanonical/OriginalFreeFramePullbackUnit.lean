import RequestProject.RelativeCanonical.OriginalFreeFrameProjectionNaturality

/-! Literal unit normalization of the coordinate projections of an original
finite-free frame after actual scheme pullback. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- Pulling a coordinate morphism back and applying the canonical unit
comparison gives precisely pullback of its original scalar section. -/
theorem pullbackProjection_unit {M : Y.Modules}
    (q : M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullback f).map q ≫ (pullbackUnitIso f).hom) =
    q ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
    (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom at hu
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q
  change q ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit Y.ringCatSheaf) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map q) at hn
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hn]
  change q ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫
    (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom = _
  rw [hu]

/-- Every coordinate of a pulled-back original frame has its literal
adjunction-unit normalization, before any choice of affine receiver. -/
theorem pullbackFreeFrame_projection_unit {M : Y.Modules} {n : ℕ}
    (t : M ≅ SheafOfModules.free (R := Y.ringCatSheaf) (Fin n))
    (j : Fin n) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Scheme.Modules.pushforward f).map
        ((((Scheme.Modules.pullback f).mapIso t ≪≫
          SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom) ≫
            freeSheafProjection X.ringCatSheaf n j) =
    t.hom ≫ freeSheafProjection Y.ringCatSheaf n j ≫
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Category.assoc]
  rw [pullbackObjFreeIso_projection]
  simpa only [Category.assoc, CategoryTheory.Functor.map_comp] using
    pullbackProjection_unit f (t.hom ≫ freeSheafProjection Y.ringCatSheaf n j)

end ArithCoh.RelativeCanonical
