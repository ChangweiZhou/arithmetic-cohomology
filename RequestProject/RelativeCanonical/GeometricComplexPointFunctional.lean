import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

/-! The original sheaf morphism to the structure sheaf induces an actual
linear functional on its point pullback. Its value on an original section is
computed by the original scheme map, using the pullback adjunction. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (a : F ⟶ SheafOfModules.unit X.ringCatSheaf)

/-- The scalar map is the original pulled-back morphism, followed by the
canonical structure-sheaf fibre comparison. -/
def geometricComplexPointFunctional : GeometricComplexPointFibre F p →ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback p).map a ≫ (pullbackUnitIso p).hom) ≫
    geometricComplexUnitFibreIso.hom).hom

/-- Literal adjunction square for the original morphism. -/
theorem geometricComplexPointFunctional_unit_square :
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F ≫
      (Scheme.Modules.pushforward p).map
        ((Scheme.Modules.pullback p).map a ≫ (pullbackUnitIso p).hom) =
    a ≫ SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv_naturality_left
    a (pullbackUnitIso p).hom
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
      (pullbackUnitIso p).hom =
      SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      p.toRingCatSheafHom
  simpa only [hu] using h

/-- Actual evaluation of the original local section, with no coordinate
compatibility premise. -/
theorem geometricComplexPointFunctional_section (U : X.Opens)
    (hp : Set.range p ⊆ (U : Set X)) (s : Γ(F, U)) :
    geometricComplexPointFunctional F p a
      (geometricComplexPointSection F p U hp s) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U ⊤ (fun x _ => hp ⟨x, rfl⟩) (a.app U s)) := by
  let b := (Scheme.Modules.pullback p).map a ≫ (pullbackUnitIso p).hom
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hp ⟨x, rfl⟩
  have hb := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf b).naturality (homOfLE htop).op) (η.app U s)
  have hs := congrArg
    (fun k : F ⟶ (Scheme.Modules.pushforward p).obj
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) => k.app U s)
    (geometricComplexPointFunctional_unit_square F p a)
  change geometricComplexUnitFibreIso.hom
    (b.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app U s))) = _
  rw [show b.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app U s)) = _ from hb]
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (b.app (p ⁻¹ᵁ U) (η.app U s))) = _
  rw [show b.app (p ⁻¹ᵁ U) (η.app U s) = p.app U (a.app U s) from hs,
    geometricComplexUnitFibreIso_hom_apply]
  rfl

end ArithCoh.RelativeCanonical
