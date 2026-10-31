import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates
import RequestProject.RelativeCanonical.GeometricComplexPointSectionScalar
import RequestProject.Archimedean.OriginalPullbackSectionComposition

/-! # M5ce-close, item 1: point coordinates of point values of sections

Generic lemmas for the Green-continuity programme (item 1 of the M5ce-close plan).

* `m5ce_pointFibreCoordinates_section`: for an ARBITRARY local frame isomorphism
  `e : F|_U ≅ O_U`, the coordinate `geometricComplexPointFibreCoordinates F p U pU hp e` of the
  point value of a section `s` is the point evaluation of its frame coefficient `e(s)`
  (the existing `geometricComplexPointFibreCoordinates_section` is the case of the frame of a
  generating section, with coefficient `1`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical

/-- **Coordinates of point values of sections, any frame.** -/
theorem m5ce_pointFibreCoordinates_section {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hpU : Set.range p ⊆ (U : Set X))
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) (s : Γ(F, U))
    (htop : ⊤ ≤ pU ⁻¹ᵁ (U.ι ⁻¹ᵁ U)) :
    geometricComplexPointFibreCoordinates F p U pU hp e
        (geometricComplexPointSection F p U hpU s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
          (pU.app (U.ι ⁻¹ᵁ U)
            (e.hom.app (U.ι ⁻¹ᵁ U) (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)))) := by
  subst hp
  let E := pointPullbackFrameIso F (pU ≫ U.ι) U pU rfl e
  let η := (Scheme.Modules.pullbackPushforwardAdjunction (pU ≫ U.ι)).unit.app F
  let htop' : ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ U := fun x _ => hpU ⟨x, rfl⟩
  have he := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf E.hom).naturality (homOfLE htop').op) (η.app U s)
  change geometricComplexUnitFibreIso.hom
    (E.hom.app ⊤
      (((Scheme.Modules.pullback (pU ≫ U.ι)).obj F).presheaf.map
        (homOfLE htop').op (η.app U s))) = _
  rw [show E.hom.app ⊤
      (((Scheme.Modules.pullback (pU ≫ U.ι)).obj F).presheaf.map
        (homOfLE htop').op (η.app U s)) = _ from he]
  have hE : E.hom.app ((pU ≫ U.ι) ⁻¹ᵁ U) (η.app U s) =
      pU.app (U.ι ⁻¹ᵁ U)
        (e.hom.app (U.ι ⁻¹ᵁ U) (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)) := by
    simpa only [E, pointPullbackFrameIso, Scheme.Modules.pullbackCongr,
      Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
      eqToIso.hom, eqToHom_refl, Category.id_comp] using
      localFramePullback_unit_section pU U.ι F e U s
  change geometricComplexUnitFibreIso.hom
    ((Scheme.Modules.presheaf (X := Spec (CommRingCat.of ℂ))
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf)).map
      (homOfLE htop').op (E.hom.app ((pU ≫ U.ι) ⁻¹ᵁ U) (η.app U s))) = _
  rw [hE, geometricComplexUnitFibreIso_hom_apply]
  rfl


/-- **Point values of pulled-back sections.** Under the composition comparison
`q^* f^* F ≅ (q ≫ f)^* F`, the point value at `q` of the pullback `f^* s` of a section `s` is the
point value of `s` at `q ≫ f`. -/
theorem m5ce_pullbackComp_pointSection {X Y : Scheme.{0}} (f : Y ⟶ X) (F : X.Modules)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) (U : X.Opens)
    (hr : Set.range q ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y))
    (hr' : Set.range (q ≫ f) ⊆ (U : Set X)) (s : Γ(F, U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullbackComp q f).app F)).toLinearEquiv
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) q (f ⁻¹ᵁ U) hr
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s)) =
    geometricComplexPointSection F (q ≫ f) U hr' s := by
  have h := pullbackComp_unit_section q f F U s
  set φ := (Scheme.Modules.pullbackComp q f).app F with hφ
  have h2 : φ.hom.app ((q ≫ f) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback f).obj F)).app (f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (q ≫ f)).unit.app F).app U s := by
    rw [← h]
    change (φ.inv ≫ φ.hom).app ((q ≫ f) ⁻¹ᵁ U) _ = _
    rw [φ.inv_hom_id]
    rfl
  let htop : ⊤ ≤ (q ≫ f) ⁻¹ᵁ U := fun x _ => hr' ⟨x, rfl⟩
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf φ.hom).naturality (homOfLE htop).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((Scheme.Modules.pullback f).obj F)).app (f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s))
  change φ.hom.app ⊤ (((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE htop).op _) = _
  rw [show φ.hom.app ⊤ (((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE htop).op _) = _ from hn, ConcreteCategory.comp_apply]
  erw [h2]
  rfl

/-- **Arithmetic coordinates of pulled-back sections**: through `q^* f^* F ≅ (q ≫ f)^* F` and an
arithmetic frame `e : F|_U ≅ O_U`, the coordinate of the point value of `f^* s` is the point
evaluation of `e(s)` at the lift `qU` of `q ≫ f`. -/
theorem m5ce_arithmeticCoordinates_pullbackSection {X Y : Scheme.{0}} (f : Y ⟶ X) (F : X.Modules)
    (U : X.Opens) (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) (qU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hqU : qU ≫ U.ι = q ≫ f)
    (hr : Set.range q ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y))
    (hr' : Set.range (q ≫ f) ⊆ (U : Set X)) (s : Γ(F, U))
    (htop : ⊤ ≤ qU ⁻¹ᵁ (U.ι ⁻¹ᵁ U)) :
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullbackComp q f).app F)).toLinearEquiv.trans
        (geometricComplexPointFibreCoordinates F (q ≫ f) U qU hqU e))
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) q (f ⁻¹ᵁ U) hr
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s)) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
          (qU.app (U.ι ⁻¹ᵁ U)
            (e.hom.app (U.ι ⁻¹ᵁ U) (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)))) := by
  rw [LinearEquiv.trans_apply, m5ce_pullbackComp_pointSection f F q U hr hr' s]
  exact m5ce_pointFibreCoordinates_section F (q ≫ f) U qU hqU hr' e s htop

end ArithCoh.RelativeCanonical
