import FaltingsRRHorizontalTraceFrameCartierFactorPairing
import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates

/-! Phase A3, (R3), frame-coordinate half (D): the dI coordinate of the point
value of the Cartier frame is the point value of the ratio `s / t'`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Geom
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierFrame

/-- The point coordinate of an arbitrary local frame `e` on the point value of a
section is the point evaluation of its `e`-coordinate. -/
theorem pointCoordinates_section {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : X.Opens) (hpV : Set.range (pU ≫ U.ι) ⊆ (V : Set X)) (s : Γ(F, V)) :
    geometricComplexPointFibreCoordinates F (pU ≫ U.ι) U pU rfl e
        (geometricComplexPointSection F (pU ≫ U.ι) V hpV s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map
          (homOfLE (show ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ V from fun x _ => hpV ⟨x, rfl⟩)).op
          (pU.app (U.ι ⁻¹ᵁ V)
            (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)))) := by
  let p := pU ≫ U.ι
  let e' := pointPullbackFrameIso F p U pU rfl e
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ V := fun x _ => hpV ⟨x, rfl⟩
  have he := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e'.hom).naturality (homOfLE htop).op) (η.app V s)
  change geometricComplexUnitFibreIso.hom
    (e'.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app V s))) = _
  rw [show e'.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app V s)) = _ from he]
  have hl := localFramePullback_unit_section pU U.ι F e V s
  have hc : e'.hom.app (p ⁻¹ᵁ V) (η.app V s) =
      pU.app (U.ι ⁻¹ᵁ V)
        (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)) := by
    refine Eq.trans ?_ hl
    simp only [e', pointPullbackFrameIso, Scheme.Modules.pullbackCongr, Iso.trans_hom,
      Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso_refl, Iso.refl_hom,
      NatTrans.id_app, Category.id_comp]
    rfl
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (e'.hom.app (p ⁻¹ᵁ V) (η.app V s))) = _
  rw [hc, geometricComplexUnitFibreIso_hom_apply]

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierFrame
