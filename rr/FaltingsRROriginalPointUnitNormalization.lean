import FaltingsRRHorizontalTensorPullbackNaturality
import FaltingsRRHorizontalTensorPointSquare
import FaltingsRRActualPositiveSectionZeroIdeal
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

/-! Right-unit normalization of the SAME tensor
point coordinate used by the signed Green datum. Both scheme pullbacks and
the original Gamma tensor comparison remain explicit. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "pointUnitSection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPositiveSectionZeroIdeal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointUnitScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointUnitTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- This is the canonical right unit, not a frame-dependent replacement. -/
theorem actualRRLineTensorPullback_rightUnit
    {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (hM : LocallyRankOne M) :
    (Scheme.Modules.pullback f).map (sheafTensorRightUnitIso M).hom =
      (lineTensorPullbackIso f M (SheafOfModules.unit X.ringCatSheaf)
        hM (locallyRankOne_unit X)).hom ≫
      sheafTensorMap (𝟙 ((Scheme.Modules.pullback f).obj M)) (pullbackUnitIso f).hom ≫
      (sheafTensorRightUnitIso ((Scheme.Modules.pullback f).obj M)).hom := by
  apply actualRRTensorPullback_hom_ext f M (SheafOfModules.unit X.ringCatSheaf) _
  intro W x r
  rw [pullbackUnit_naturality, (pointUnitSection% positiveZeroRightUnit_tmul)]
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W)
    ((show Γ(X, W) from r) • x) = _
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [actualRRLineTensorPullback_unit_tmul, sheafTensorSection_map,
    (pointUnitSection% positiveZeroRightUnit_tmul)]
  erw [ArithCoh.Archimedean.ThetaFamily.originalPullbackUnit_scalar]
  rfl

/-- Section scalars act on Spec-Gamma coordinates through the original
global-sections isomorphism. -/
private theorem actualRRSpecGamma_smul (F : (Spec (CommRingCat.of ℂ)).Modules)
    (eF : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj F ≃ₗ[ℂ] ℂ)
    (c : Γ(Spec (CommRingCat.of ℂ), ⊤)) (w : Γ(F, ⊤)) :
    eF (show (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj F from c • w) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv c * eF w := by
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom).2 c
  rw [Iso.hom_inv_id_apply, ← smul_eq_mul, ← map_smul]
  rfl

/-- The Spec-Gamma tensor map sends the unit section to the actual scalar
one; consequently its right-unit coordinate is exactly the original one. -/
private theorem actualRRSpecTensor_rightUnit
    (F G : (Spec (CommRingCat.of ℂ)).Modules)
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) F)]
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) G)]
    (eF : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj F ≃ₗ[ℂ] ℂ)
    (u : G ≅ SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf)
    (z : (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj (sheafTensor F G)) :
    let eG := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso u ≪≫
      geometricComplexUnitFibreIso).toLinearEquiv
    actualRRSpecTensorProductCoordinate F G eF eG z =
      eF ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (sheafTensorMap (𝟙 F) u.hom ≫ (sheafTensorRightUnitIso F).hom) z) := by
  let eG := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso u ≪≫
    geometricComplexUnitFibreIso).toLinearEquiv
  let T := specGammaTensorIso F G eF eG
  suffices h : ∀ t, actualRRSpecTensorProductCoordinate F G eF eG (T.inv t) =
      eF ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (sheafTensorMap (𝟙 F) u.hom ≫ (sheafTensorRightUnitIso F).hom) (T.inv t)) by
    simpa only [Iso.hom_inv_id_apply] using h (T.hom z)
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simpa only [map_add] using congrArg₂ (· + ·) ht hs
  | tmul x y =>
      have h1 : actualRRSpecTensorProductCoordinate F G eF eG (T.inv (x ⊗ₜ[ℂ] y)) =
          eF x * eG y := by
        simp only [actualRRSpecTensorProductCoordinate, LinearEquiv.trans_apply]
        rw [show (specGammaTensorIso F G eF eG).toLinearEquiv (T.inv (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y from
          Iso.inv_hom_id_apply T _]
        rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]
      rw [h1, show T.inv (x ⊗ₜ[ℂ] y) = sheafTensorSection F G ⊤
        (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y) from
          specGammaTensorIso_inv_tmul F G eF eG x y, Functor.map_comp,
        ConcreteCategory.comp_apply]
      erw [sheafTensorSection_map, (pointUnitSection% positiveZeroRightUnit_tmul)]
      rw [actualRRSpecGamma_smul F eF, mul_comm]
      exact congrArg₂ (· * ·)
        (ArithCoh.RelativeCanonical.geometricComplexUnitFibreIso_hom_apply _) rfl

/-- The exact double-pullback scalar coordinate respects the original right
unit. This is the unit specialization needed twice for a singleton word. -/
theorem actualRRLiteralTensorPointCoordinates_rightUnit
    {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M : X.Modules) (hM : LocallyRankOne M)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (z : GeometricComplexPointFibre
      ((Scheme.Modules.pullback f).obj (sheafTensor M (SheafOfModules.unit X.ringCatSheaf))) q) :
    let eU := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback q).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso q) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
    (pointUnitScalar% actualRRLiteralTensorPointCoordinates_receiver)
      f q M (SheafOfModules.unit X.ringCatSheaf) hM (locallyRankOne_unit X) eM eU z =
    eM ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback q).map
        ((Scheme.Modules.pullback f).map (sheafTensorRightUnitIso M).hom)) z) := by
  let M' := (Scheme.Modules.pullback f).obj M
  let U' := (Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf)
  let A := (Scheme.Modules.pullback q).obj M'
  let B := (Scheme.Modules.pullback q).obj U'
  have hM' := pullback_locallyRankOne f M hM
  have hU' := pullback_locallyRankOne f _ (locallyRankOne_unit X)
  have hA := pullback_locallyRankOne q M' hM'
  have hB := pullback_locallyRankOne q U' hU'
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A) := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A hA
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B) := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B hB
  let u := (Scheme.Modules.pullback q).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso q
  let t := (Scheme.Modules.pullback q).mapIso
      (lineTensorPullbackIso f M (SheafOfModules.unit X.ringCatSheaf) hM (locallyRankOne_unit X)) ≪≫
    lineTensorPullbackIso q M' U' hM' hU'
  change actualRRSpecTensorProductCoordinate A B eM
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso u ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv)
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso t).hom z) = _
  rw [actualRRSpecTensor_rightUnit A B eM u]
  have hm := actualRRLineTensorPullback_rightUnit f M hM
  have hq := actualRRLineTensorPullback_rightUnit q M' hM'
  have hn := actualRRLineTensorPullback_natural q M' U' M'
    (SheafOfModules.unit Y.ringCatSheaf) hM' hU' hM' (locallyRankOne_unit Y)
    (𝟙 M') (pullbackUnitIso f).hom
  have key : (Scheme.Modules.pullback q).map
        (lineTensorPullbackIso f M (SheafOfModules.unit X.ringCatSheaf) hM
          (locallyRankOne_unit X)).hom ≫
      (lineTensorPullbackIso q M' U' hM' hU').hom ≫
      sheafTensorMap (𝟙 A) ((Scheme.Modules.pullback q).map (pullbackUnitIso f).hom ≫
        (pullbackUnitIso q).hom) ≫ (sheafTensorRightUnitIso A).hom =
      (Scheme.Modules.pullback q).map
        ((Scheme.Modules.pullback f).map (sheafTensorRightUnitIso M).hom) := by
    have e : sheafTensorMap (𝟙 A) ((Scheme.Modules.pullback q).map (pullbackUnitIso f).hom ≫
        (pullbackUnitIso q).hom) =
        sheafTensorMap (𝟙 A) ((Scheme.Modules.pullback q).map (pullbackUnitIso f).hom) ≫
          sheafTensorMap (𝟙 A) (pullbackUnitIso q).hom := by
      rw [← sheafTensorMap_comp, Category.id_comp]
    rw [hm, Functor.map_comp, Functor.map_comp, hq, reassoc_of% hn,
      CategoryTheory.Functor.map_id, e]
    rfl
  rw [← key]
  simp only [t, u, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ConcreteCategory.comp_apply]
  rfl

/-- The arithmetic fibre tensor equivalence is the Spec-Gamma tensor iso after
the two literal pullback tensor maps; the scalar coordinates cancel. -/
private theorem actualRRArithmeticTensorFibreEquiv_apply
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (x : ArithCoh.Archimedean.ComplexRationalPoint C σ)
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ M) x.val ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ N) x.val ≃ₗ[ℂ] ℂ)
    (z : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ (sheafTensor M N)) x.val)
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback x.val).obj ((Scheme.Modules.pullback
        (ArithCoh.Archimedean.complexFibreι C σ)).obj M)))]
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback x.val).obj ((Scheme.Modules.pullback
        (ArithCoh.Archimedean.complexFibreι C σ)).obj N)))] :
    (pointUnitTensor% actualRRArithmeticTensorFibreEquiv) C σ x M N hM hN eM eN z =
      (specGammaTensorIso _ _ eM eN).hom
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
          ((Scheme.Modules.pullback x.val).map
              (lineTensorPullbackIso (ArithCoh.Archimedean.complexFibreι C σ) M N hM hN).hom ≫
            (lineTensorPullbackIso x.val _ _
              (pullback_locallyRankOne _ M hM) (pullback_locallyRankOne _ N hN)).hom) z) := by
  simp only [pointUnitTensor% actualRRArithmeticTensorFibreEquiv.eq_1,
    pointUnitScalar% actualRRLiteralTensorPointCoordinates_receiver.eq_1,
    LinearEquiv.trans_apply]
  exact (LinearEquiv.symm_apply_eq _).mpr rfl

/-- The original arithmetic fibre tensor comparison is natural. This is just
the two existing pullback squares followed by the normalized Spec-Gamma one. -/
theorem actualRRArithmeticTensorFibre_natural
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (x : ArithCoh.Archimedean.ComplexRationalPoint C σ)
    (M N M' N' : C.X.Modules)
    (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (hM' : LocallyRankOne M') (hN' : LocallyRankOne N')
    (eM : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ M) x.val ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ N) x.val ≃ₗ[ℂ] ℂ)
    (eM' : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ M') x.val ≃ₗ[ℂ] ℂ)
    (eN' : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ N') x.val ≃ₗ[ℂ] ℂ)
    (a : M ⟶ M') (b : N ⟶ N')
    (z : GeometricComplexPointFibre (ArithCoh.Archimedean.complexLine C σ (sheafTensor M N)) x.val) :
    let F := Scheme.Modules.pullback (ArithCoh.Archimedean.complexFibreι C σ) ⋙
      Scheme.Modules.pullback x.val ⋙ moduleSpecΓFunctor (R := CommRingCat.of ℂ)
    (pointUnitTensor% actualRRArithmeticTensorFibreEquiv) C σ x M' N' hM' hN' eM' eN'
      (F.map (sheafTensorMap a b) z) =
    TensorProduct.map (F.map a).hom (F.map b).hom
      ((pointUnitTensor% actualRRArithmeticTensorFibreEquiv) C σ x M N hM hN eM eN z) := by
  let p := ArithCoh.Archimedean.complexFibreι C σ
  let PB := Scheme.Modules.pullback p
  let P := Scheme.Modules.pullback x.val
  let Γ := moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let F := PB ⋙ P ⋙ Γ
  let A := P.obj (PB.obj M)
  let B := P.obj (PB.obj N)
  let A' := P.obj (PB.obj M')
  let B' := P.obj (PB.obj N')
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A) := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p M hM))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B) := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p N hN))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A') := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A'
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p M' hM'))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B') := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B'
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p N' hN'))
  have h₁ := actualRRLineTensorPullback_natural p M N M' N' hM hN hM' hN' a b
  have h₂ := actualRRLineTensorPullback_natural x.val (PB.obj M) (PB.obj N)
    (PB.obj M') (PB.obj N') (pullback_locallyRankOne p M hM)
    (pullback_locallyRankOne p N hN) (pullback_locallyRankOne p M' hM')
    (pullback_locallyRankOne p N' hN') (PB.map a) (PB.map b)
  have hmor : P.map (PB.map (sheafTensorMap a b)) ≫ P.map (lineTensorPullbackIso p M' N' hM' hN').hom ≫
      (lineTensorPullbackIso x.val (PB.obj M') (PB.obj N')
        (pullback_locallyRankOne p M' hM') (pullback_locallyRankOne p N' hN')).hom =
      (P.map (lineTensorPullbackIso p M N hM hN).hom ≫
        (lineTensorPullbackIso x.val (PB.obj M) (PB.obj N)
          (pullback_locallyRankOne p M hM) (pullback_locallyRankOne p N hN)).hom) ≫
        sheafTensorMap (P.map (PB.map a)) (P.map (PB.map b)) := by
    rw [← P.map_comp_assoc, h₁, P.map_comp, Category.assoc, Category.assoc, h₂]
  have h := actualRRSpecGammaTensor_natural A B A' B' eM eN eM' eN'
    (P.map (PB.map a)) (P.map (PB.map b))
    (Γ.map (P.map (lineTensorPullbackIso p M N hM hN).hom ≫
      (lineTensorPullbackIso x.val (PB.obj M) (PB.obj N)
        (pullback_locallyRankOne p M hM) (pullback_locallyRankOne p N hN)).hom) z)
  dsimp only
  rw [actualRRArithmeticTensorFibreEquiv_apply, actualRRArithmeticTensorFibreEquiv_apply]
  have hz := congrArg (fun φ => ConcreteCategory.hom (Γ.map φ) z) hmor
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hz h ⊢
  simp only [Functor.comp_map, PB, P, Γ, p] at hz h ⊢
  erw [hz]
  exact h
end ArithCoh.Faltings.RiemannRochConstruction
