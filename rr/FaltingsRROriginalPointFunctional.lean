import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates
import RequestProject.Archimedean.OriginalConormalFrameRefinement

/-! SOURCE ONLY / UNCOMPILED. One coefficient readback for the actual map
from a line to the unit. This is used only for the original prime ideal
inclusion in its already selected arithmetic frame. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The two unit maps already used by restriction and pullback agree. -/
theorem originalRestrictionPullback_unit
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
      (SheafOfModules.unit Y.ringCatSheaf) ≫ (pullbackUnitIso f).hom =
        (Scheme.Modules.restrictUnitIso f).hom := by
  apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right,
    Scheme.Modules.restrictFunctorIsoPullback,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change (SheafOfModules.pullbackPushforwardAdjunction (F := TopologicalSpace.Opens.map f.base)
    f.toRingCatSheafHom).homEquiv _ _
    (SheafOfModules.pullbackObjUnitToUnit (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom) = _
  rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  apply Scheme.Modules.hom_ext
  intro V
  ext r
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.pushforward_map_app]
  change f.app V r = (f.appIso (f ⁻¹ᵁ V)).hom
    (Y.presheaf.map (homOfLE (f.image_preimage_le V)).op r)
  simp only [Scheme.Hom.appIso_hom', Scheme.Hom.appLE]
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, ← Scheme.Hom.naturality,
    Category.assoc, ← Functor.map_comp]
  rw [show (((TopologicalSpace.Opens.map f.base).map (homOfLE (f.image_preimage_le V)).op.unop).op ≫
      (homOfLE (Scheme.Hom.preimage_mono f (f.image_preimage_le V))).op) = 𝟙 _ from
    Subsingleton.elim _ _]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]


/-- The local coefficient is measured through the same restriction/pullback
comparison as the geometric frame, not an independently chosen unit map. -/
def originalPointFunctionalLocalCoefficient
    {X : Scheme.{0}} (F : X.Modules)
    (a : F ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Γ(U.toScheme, ⊤) :=
  (e.inv ≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F ≫
    (Scheme.Modules.pullback U.ι).map a ≫ (pullbackUnitIso U.ι).hom).app ⊤ (1 : Γ(U.toScheme, ⊤))

theorem originalPointFunctionalLocalCoefficient_restrict
    {X : Scheme.{0}} (F : X.Modules)
    (a : F ⟶ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    originalPointFunctionalLocalCoefficient F a U e =
      (e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map a ≫
        (Scheme.Modules.restrictUnitIso U.ι).hom).app ⊤ (1 : Γ(U.toScheme, ⊤)) := by
  unfold originalPointFunctionalLocalCoefficient
  rw [← (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.naturality_assoc a,
    originalRestrictionPullback_unit]

/-- The frame-coordinate scalar of the actual fibre functional equals the
actual point evaluation of its original local coefficient. -/
theorem originalPointFunctional_coordinate
    {X : Scheme.{0}} (F : X.Modules)
    (a : F ⟶ SheafOfModules.unit X.ringCatSheaf)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (v : GeometricComplexPointFibre F p) :
    geometricComplexUnitFibreIso.hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback p).map a ≫ (pullbackUnitIso p).hom) v) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (pU.app ⊤ (originalPointFunctionalLocalCoefficient F a U e)) *
        geometricComplexPointFibreCoordinates F p U pU hp e v := by
  let b : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    e.inv ≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app F ≫
      (Scheme.Modules.pullback U.ι).map a ≫ (pullbackUnitIso U.ι).hom
  let P := pointPullbackFrameIso F p U pU hp e
  let Q := (Scheme.Modules.pullback p).map a ≫ (pullbackUnitIso p).hom
  have hmap : P.inv ≫ Q = pullbackUnitEndomorphism pU b := by
    subst p
    dsimp only [P, Q, pointPullbackFrameIso, pullbackUnitEndomorphism, b,
      Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Functor.mapIso_inv,
      Scheme.Modules.pullbackCongr]
    simp only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
      Category.assoc]
    rw [← (Scheme.Modules.pullbackComp pU U.ι).hom.naturality_assoc a,
      originalPullbackUnitIso_comp]
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  let c := geometricComplexPointFibreCoordinates F p U pU hp e
  let l : GeometricComplexPointFibre F p →ₗ[ℂ] ℂ :=
    geometricComplexUnitFibreIso.hom.hom.comp
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map Q).hom
  have hv : v = c v • c.symm 1 := by
    apply c.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hc : l (c.symm 1) = geometricComplexUnitEndomorphismScalar
      (pullbackUnitEndomorphism pU b) := by
    rw [← hmap]
    simp only [geometricComplexUnitEndomorphismScalar, l, c,
      geometricComplexPointFibreCoordinates, Functor.map_comp,
      LinearMap.comp_apply, ConcreteCategory.comp_apply]
    rfl
  change l v = _
  rw [show l v = l (c v • c.symm 1) from congrArg l hv, map_smul, hc,
    geometricComplexUnitEndomorphismScalar_pullback, smul_eq_mul, mul_comm]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction
