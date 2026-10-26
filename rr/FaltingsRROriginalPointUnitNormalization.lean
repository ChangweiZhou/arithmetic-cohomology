import FaltingsRRHorizontalTensorPullbackNaturality
import FaltingsRRHorizontalTensorPointSquare
import FaltingsRRActualPositiveSectionZeroIdeal
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

/-! SOURCE ONLY / UNCOMPILED. Right-unit normalization of the SAME tensor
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
  change (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W) (r • x) = _
  rw [map_smul]
  rw [actualRRLineTensorPullback_unit_tmul, sheafTensorSection_map,
    (pointUnitSection% positiveZeroRightUnit_tmul)]
  change f.app W r • _ =
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).app W r) • _
  rw [ArithCoh.Archimedean.originalPullbackUnit_scalar]

/-- The Spec-Gamma tensor map sends the unit section to the actual scalar
one; consequently its right-unit coordinate is exactly the original one. -/
private theorem actualRRSpecTensor_rightUnit
    (F G : (Spec (CommRingCat.of ℂ)).Modules)
    [IsIso F.fromTildeΓ] [IsIso G.fromTildeΓ]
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
      rw [show T.inv (x ⊗ₜ[ℂ] y) = sheafTensorSection F G ⊤
        (x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)] y) from
          specGammaTensorIso_inv_tmul F G eF eG x y]
      simp only [actualRRSpecTensorProductCoordinate, LinearEquiv.trans_apply,
        specGammaTensorIso_section, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
        Functor.map_comp, ConcreteCategory.comp_apply]
      rw [sheafTensorSection_map, (pointUnitSection% positiveZeroRightUnit_tmul)]
      change eF x * eG y = eF (eG y • x)
      rw [map_smul, smul_eq_mul, mul_comm]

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
  letI : IsIso A.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A hA
  letI : IsIso B.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B hB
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
  simp only [t, u, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, ← ConcreteCategory.comp_apply]
  congr 2
  rw [← hn, ← hq, ← Functor.map_comp, ← hm]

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
  letI : IsIso A.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p M hM))
  letI : IsIso B.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p N hN))
  letI : IsIso A'.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) A'
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p M' hM'))
  letI : IsIso B'.fromTildeΓ := (pointUnitScalar% actualRRLocallyRankOneCounit_receiver) B'
    (pullback_locallyRankOne x.val _ (pullback_locallyRankOne p N' hN'))
  have h₁ := actualRRLineTensorPullback_natural p M N M' N' hM hN hM' hN' a b
  have h₂ := actualRRLineTensorPullback_natural x.val (PB.obj M) (PB.obj N)
    (PB.obj M') (PB.obj N') (pullback_locallyRankOne p M hM)
    (pullback_locallyRankOne p N hN) (pullback_locallyRankOne p M' hM')
    (pullback_locallyRankOne p N' hN') (PB.map a) (PB.map b)
  have h := actualRRSpecGammaTensor_natural A B A' B' eM eN eM' eN'
    (P.map (PB.map a)) (P.map (PB.map b))
    (Γ.map ((P.mapIso (lineTensorPullbackIso p M N hM hN) ≪≫
      lineTensorPullbackIso x.val (PB.obj M) (PB.obj N)
        (pullback_locallyRankOne p M hM) (pullback_locallyRankOne p N hN)).hom) z)
  simpa only [pointUnitTensor% actualRRArithmeticTensorFibreEquiv,
    pointUnitScalar% actualRRLiteralTensorPointCoordinates_receiver,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, F,
    Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ← ConcreteCategory.comp_apply, Category.assoc, ← h₂, ← Functor.map_comp, ← h₁] using h
end ArithCoh.Faltings.RiemannRochConstruction
