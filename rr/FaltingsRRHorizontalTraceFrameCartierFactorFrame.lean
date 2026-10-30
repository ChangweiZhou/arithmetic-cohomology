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

/-- `pointCoordinates_section` for an arbitrary point factorization `pU ≫ U.ι = p`. -/
theorem pointCoordinates_section' {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : X.Opens) (hpV : Set.range p ⊆ (V : Set X)) (s : Γ(F, V)) :
    geometricComplexPointFibreCoordinates F p U pU hp e
        (geometricComplexPointSection F p V hpV s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        ((Spec (CommRingCat.of ℂ)).presheaf.map
          (homOfLE (show ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ V from fun x _ => by
            rw [hp]; exact hpV ⟨x, rfl⟩)).op
          (pU.app (U.ι ⁻¹ᵁ V)
            (e.hom.app (U.ι ⁻¹ᵁ V) (F.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op s)))) := by
  subst hp
  exact pointCoordinates_section F U pU e V hpV s

/-- Point evaluation of a section through a complex point. -/
def ptEval {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f : Γ(Y, W)) : ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    (p.appLE W ⊤ (fun x _ => h ⟨x, rfl⟩) f)

theorem ptEval_mul {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f g : Γ(Y, W)) :
    ptEval p W h (f * g) = ptEval p W h f * ptEval p W h g := by
  unfold ptEval
  rw [map_mul, map_mul]

theorem ptEval_res {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) {W W' : Y.Opens}
    (hWW : W' ≤ W) (h : Set.range p ⊆ (W : Set Y)) (h' : Set.range p ⊆ (W' : Set Y))
    (f : Γ(Y, W)) :
    ptEval p W' h' (Y.presheaf.map (homOfLE hWW).op f) = ptEval p W h f := by
  unfold ptEval
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

theorem ptEval_comp {Y Z : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (g : Y ⟶ Z)
    (V : Z.Opens) (h : Set.range (p ≫ g) ⊆ (V : Set Z))
    (h' : Set.range p ⊆ ((g ⁻¹ᵁ V : Y.Opens) : Set Y)) (f : Γ(Z, V)) :
    ptEval (p ≫ g) V h f = ptEval p (g ⁻¹ᵁ V) h' (g.app V f) := by
  unfold ptEval
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.comp_appLE]

theorem ptEval_top_map {Y : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ Y) (W : Y.Opens)
    (h : Set.range p ⊆ (W : Set Y)) (f : Γ(Y, W)) :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      ((Spec (CommRingCat.of ℂ)).presheaf.map
        (homOfLE (show ⊤ ≤ p ⁻¹ᵁ W from fun x _ => h ⟨x, rfl⟩)).op (p.app W f)) =
      ptEval p W h f := by
  unfold ptEval
  rw [Scheme.Hom.appLE]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierFrame
