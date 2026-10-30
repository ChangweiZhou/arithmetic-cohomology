import RequestProject.Faltings.Calculus.ActualOriginalResidueRawNormalization
import RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric
import RequestProject.RelativeCanonical.LocalFramePullbackSection

/-! Exact original/native raw-frame point calibration for the canonical
metric/old1798Gram consumer. Generic unit steps are private implementation;
actual original residue frames remain the public geometric objects. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration

private theorem pointFrame_unit_normalized {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F,U))
    (he : e.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = (1 : Γ(U.toScheme,⊤))) :
    (pointPullbackFrameIso F p U pU hp e).hom.app (p ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s) =
      (1 : Γ(Spec (CommRingCat.of ℂ),p ⁻¹ᵁ U)) := by
  subst p
  have htop (V : U.toScheme.Opens) (hV : V = ⊤) (hVU : U.ι ''ᵁ V ≤ U) :
      e.hom.app V (F.presheaf.map (homOfLE hVU).op s) = (1 : Γ(U.toScheme,V)) := by
    subst V
    exact he
  have he' := htop (U.ι ⁻¹ᵁ U) U.ι_preimage_self (U.ι.image_preimage_le U)
  have h := localFramePullback_unit_section pU U.ι F e U s
  rw [he',map_one] at h
  simpa only [pointPullbackFrameIso,Scheme.Modules.pullbackCongr,
    Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Functor.mapIso_hom,
    eqToIso.hom,eqToHom_refl,Category.id_comp] using h

private theorem originalPointCoordinate_normalized {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X))
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F,U))
    (he : e.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = (1 : Γ(U.toScheme,⊤))) :
    geometricComplexPointFibreCoordinates F p U pU hp e (geometricComplexPointSection F p U hr s) = 1 := by
  let d := pointPullbackFrameIso F p U pU hp e
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  have hd := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf d.hom).naturality (homOfLE htop).op) (η.app U s)
  change geometricComplexUnitFibreIso.hom
    (d.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app U s))) = (1 : ℂ)
  rw [show d.hom.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
    (homOfLE htop).op (η.app U s)) = _ from hd]
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (d.hom.app (p ⁻¹ᵁ U) (η.app U s))) = (1 : ℂ)
  rw [pointFrame_unit_normalized F p U pU hp e s he,map_one,geometricComplexUnitFibreIso_hom_apply]
  exact (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.map_one


private theorem tensorFrame_top_normalized {X : Scheme.{0}} {F G : X.Modules}
    {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i, U i) = ⊤) (i : ι) (s : Γ(sheafTensor F G,U i))
    (hs : tensorLineCoordinate U A B hU i (U i) le_rfl s = 1) :
    (((Scheme.Modules.restrictFunctor (U i).ι).mapIso
      (tensorLineFrameIso U A B hU)) ≪≫ chartRestrictIso _ i).hom.app ⊤
      ((sheafTensor F G).presheaf.map (eqToHom (U i).ι_image_top).op s) =
      (1 : Γ((U i).toScheme,⊤)) := by
  let T := tensorLineFrameIso U A B hU
  let g := productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)
  have hgen : T.hom.app (U i) s = (chartSections g i le_rfl).symm 1 := by
    apply (chartSections g i le_rfl).injective
    exact hs.trans (LinearEquiv.apply_symm_apply _ _).symm
  change (chartRestrictIso g i).hom.app ⊤
    (T.hom.app ((U i).ι ''ᵁ ⊤)
      ((sheafTensor F G).presheaf.map (eqToHom (U i).ι_image_top).op s)) = _
  have hn : T.hom.app ((U i).ι ''ᵁ ⊤)
      ((sheafTensor F G).presheaf.map (eqToHom (U i).ι_image_top).op s) =
      (chartModule U g).presheaf.map (eqToHom (U i).ι_image_top).op
        (T.hom.app (U i) s) :=
    PresheafOfModules.naturality_apply T.hom.val (eqToHom (U i).ι_image_top).op s
  rw [hn,hgen]
  exact serreChartRestrictIso_generator g i

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- The ORIGINAL tensor frame normalizes its SAME genuine unit section. -/
theorem actualOriginalResidueFrame_unit (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueFrame C E k).hom.app ⊤
      ((actualHorizontalResidueLine C E).presheaf.map
        (eqToHom (actualResidueFrameOpen C E k).ι_image_top).op
        (((actualHorizontalResidueCoordinates C E k).e _ le_rfl).symm 1)) =
      (1 : Γ((actualResidueFrameOpen C E k).toScheme,⊤)) :=
  tensorFrame_top_normalized (actualResidueFrameOpen C E)
    (actualResidueOmegaCoordinates C E) (actualResidueInverseCoordinates C E)
    (actualResidueFrameOpen_covers C E) k _
    (LinearEquiv.apply_symm_apply _ _)

/-- SAME original unit remains normalized after genuine E pullback. -/
theorem actualOriginalResidueRestrictionFrame_unit (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueRestrictionFrame C E k).hom.app ⊤
      ((actualHorizontalResidueRestriction C E).presheaf.map
        (eqToHom (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).ι_image_top).op
        (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
          (actualHorizontalResidueLine C E)).app (actualResidueFrameOpen C E k)
          (((actualHorizontalResidueCoordinates C E k).e _ le_rfl).symm 1))) =
      (1 : Γ((E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).toScheme,⊤)) := by
  have h := serrePullbackLocalFrame_unit E.ι (actualHorizontalResidueLine C E)
    (actualResidueFrameOpen C E k) (actualHorizontalResidueFrame C E k)
    (((actualHorizontalResidueCoordinates C E k).e _ le_rfl).symm 1)
  rw [actualOriginalResidueFrame_unit] at h
  exact h.trans (((E.ι ∣_ actualResidueFrameOpen C E k).app ⊤).hom.map_one)

/-- EVERY genuine divisor point over this frame sends the SAME actual
pulled-back raw generator to one in the ORIGINAL point coordinate. -/
theorem actualOriginalResiduePointCoordinate_unit (k : actualResidueFrameIndex C)
    (p : Spec (CommRingCat.of ℂ) ⟶ E.D)
    (pU : Spec (CommRingCat.of ℂ) ⟶ (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).toScheme)
    (hp : pU ≫ (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).ι = p)
    (hr : Set.range p ⊆ (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k : Set E.D)) :
    geometricComplexPointFibreCoordinates (actualHorizontalResidueRestriction C E) p
      (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) pU hp
      (actualHorizontalResidueRestrictionFrame C E k)
      (geometricComplexPointSection (actualHorizontalResidueRestriction C E) p _ hr
        (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
          (actualHorizontalResidueLine C E)).app (actualResidueFrameOpen C E k)
          (((actualHorizontalResidueCoordinates C E k).e _ le_rfl).symm 1))) = 1 :=
  originalPointCoordinate_normalized _ p _ pU hp hr _ _
    (actualOriginalResidueRestrictionFrame_unit C E k)
end ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration
