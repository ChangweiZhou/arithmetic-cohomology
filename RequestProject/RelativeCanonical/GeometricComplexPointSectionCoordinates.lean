import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

/-! The genuine point-fibre image of an original generating section is the
unit vector of its actual pulled-back frame. This will identify frames across
restrictions without supplying a coordinate compatibility hypothesis. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hpU : Set.range p ⊆ (U : Set X))
  (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn s U)

/-- The original local generating section has unit coefficient under the
canonical point pullback comparison, before restricting to the top open. -/
theorem pointPullbackFrameIso_unit_generator :
    (pointPullbackFrameIso F p U pU hp
      (sectionFrameRestrictionUnitIso F U s hs)).hom.app (p ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s) =
      (1 : Γ(Spec (CommRingCat.of ℂ), p ⁻¹ᵁ U)) := by
  subst p
  simpa only [pointPullbackFrameIso, Scheme.Modules.pullbackCongr,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    eqToIso.hom, eqToHom_refl, Category.id_comp] using
    localFramePullback_unit_generator F U s hs pU

/-- The actual point-fibre element, constructed from the original section,
has scalar coordinate one in the independently constructed local frame. -/
theorem geometricComplexPointFibreCoordinates_section :
    geometricComplexPointFibreCoordinates F p U pU hp
      (sectionFrameRestrictionUnitIso F U s hs)
      (geometricComplexPointSection F p U hpU s) = 1 := by
  let e := pointPullbackFrameIso F p U pU hp
    (sectionFrameRestrictionUnitIso F U s hs)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hpU ⟨x, rfl⟩
  have he := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e.hom).naturality (homOfLE htop).op)
    (η.app U s)
  change geometricComplexUnitFibreIso.hom
    (e.hom.app ⊤
      (((Scheme.Modules.pullback p).obj F).presheaf.map
        (homOfLE htop).op (η.app U s))) = (1 : ℂ)
  rw [show e.hom.app ⊤
      (((Scheme.Modules.pullback p).obj F).presheaf.map
        (homOfLE htop).op (η.app U s)) = _ from he]
  change geometricComplexUnitFibreIso.hom
    ((Scheme.Modules.presheaf (X := Spec (CommRingCat.of ℂ))
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf)).map
      (homOfLE htop).op (e.hom.app (p ⁻¹ᵁ U) (η.app U s))) = (1 : ℂ)
  rw [show e.hom.app (p ⁻¹ᵁ U) (η.app U s) =
      (1 : Γ(Spec (CommRingCat.of ℂ), p ⁻¹ᵁ U)) from
    pointPullbackFrameIso_unit_generator F p U pU hp s hs]
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (1 : Γ(Spec (CommRingCat.of ℂ), p ⁻¹ᵁ U))) = _
  rw [show (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (1 : Γ(Spec (CommRingCat.of ℂ), p ⁻¹ᵁ U)) =
      (1 : Γ(Spec (CommRingCat.of ℂ), ⊤)) from
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op).hom.map_one,
    geometricComplexUnitFibreIso_hom_apply]
  exact (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.map_one

end ArithCoh.RelativeCanonical
