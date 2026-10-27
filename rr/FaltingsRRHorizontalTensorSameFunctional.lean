import FaltingsRROriginalPointUnitNormalization
import FaltingsRRHorizontalTensorPasting

/-! The actual two-pullback point tensor map and its
right-unit contraction use precisely the same scalar as the original map
Q -> O. No map is assumed to arise from an ambient scheme. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct
local macro "sameFunctionalScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Canonical unit coordinate after the specified two actual pullbacks. -/
def actualRRDoublePullbackUnitCoordinate
    {X Y : Scheme.{0}} (f : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj
      (SheafOfModules.unit X.ringCatSheaf)) q ≃ₗ[ℂ] ℂ :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso q) ≪≫
      geometricComplexUnitFibreIso).toLinearEquiv

/-- Exact scalar of a functional after the specified actual pullbacks. -/
def actualRRDoublePullbackFunctionalScalar
    {X Y : Scheme.{0}} (f : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (Q : X.Modules)
    (eQ : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj Q) q ≃ₗ[ℂ] ℂ)
    (j : Q ⟶ SheafOfModules.unit X.ringCatSheaf) : ℂ :=
  actualRRDoublePullbackUnitCoordinate f q
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map j)) (eQ.symm 1))

/-- The two literal maps have the SAME scalar. This includes the actual
right-unit contraction, not just an id tensor j map with the wrong target. -/
theorem actualRRDoublePullbackTensor_sameFunctional
    {X Y : Scheme.{0}} (f : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (P Q : X.Modules) (hP : LocallyRankOne P) (hQ : LocallyRankOne Q)
    (eP : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj P) q ≃ₗ[ℂ] ℂ)
    (eQ : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj Q) q ≃ₗ[ℂ] ℂ)
    (j : Q ⟶ SheafOfModules.unit X.ringCatSheaf)
    (z : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj (sheafTensor P Q)) q) :
    eP ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map
        (sheafTensorMap (𝟙 P) j ≫ (sheafTensorRightUnitIso P).hom))) z) =
    actualRRDoublePullbackFunctionalScalar f q Q eQ j *
      (sameFunctionalScalar% actualRRLiteralTensorPointCoordinates_receiver)
        f q P Q hP hQ eP eQ z := by
  let PB := Scheme.Modules.pullback f
  let QB := Scheme.Modules.pullback q
  let Γ := moduleSpecΓFunctor (R := CommRingCat.of ℂ)
  let U := SheafOfModules.unit X.ringCatSheaf
  let A := QB.obj (PB.obj P)
  let B := QB.obj (PB.obj Q)
  let D := QB.obj (PB.obj U)
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A) :=
    (sameFunctionalScalar% actualRRLocallyRankOneCounit_receiver) A
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f P hP))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B) :=
    (sameFunctionalScalar% actualRRLocallyRankOneCounit_receiver) B
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f Q hQ))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) D) :=
    (sameFunctionalScalar% actualRRLocallyRankOneCounit_receiver) D
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f U (locallyRankOne_unit X)))
  let eU := actualRRDoublePullbackUnitCoordinate f q
  have h₁ := actualRRLineTensorPullback_natural f P Q P U hP hQ hP
    (locallyRankOne_unit X) (𝟙 P) j
  have h₂ := actualRRLineTensorPullback_natural q (PB.obj P) (PB.obj Q)
    (PB.obj P) (PB.obj U) (pullback_locallyRankOne f P hP)
    (pullback_locallyRankOne f Q hQ) (pullback_locallyRankOne f P hP)
    (pullback_locallyRankOne f U (locallyRankOne_unit X)) (𝟙 (PB.obj P)) (PB.map j)
  have hn : QB.map (PB.map (sheafTensorMap (𝟙 P) j)) ≫
      (actualRRDoubleTensorPullbackIso f q P U hP (locallyRankOne_unit X)).hom =
    (actualRRDoubleTensorPullbackIso f q P Q hP hQ).hom ≫
      sheafTensorMap (𝟙 A) (QB.map (PB.map j)) := by
    simp only [actualRRDoubleTensorPullbackIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp]
    simp only [CategoryTheory.Functor.map_id, Category.assoc]
    rw [h₂, CategoryTheory.Functor.map_id]
  have hu := actualRRLiteralTensorPointCoordinates_rightUnit f q P hP eP
    (Γ.map (QB.map (PB.map (sheafTensorMap (𝟙 P) j))) z)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  erw [← hu]
  change actualRRSpecTensorProductCoordinate A D eP eU
    (Γ.map ((QB.map (PB.map (sheafTensorMap (𝟙 P) j))) ≫
      (actualRRDoubleTensorPullbackIso f q P U hP (locallyRankOne_unit X)).hom) z) = _
  rw [hn, Functor.map_comp]
  exact actualRRSpecTensor_sameScalar A B D eP eQ eU (QB.map (PB.map j))
    (Γ.map (actualRRDoubleTensorPullbackIso f q P Q hP hQ).hom z)
end ArithCoh.Faltings.RiemannRochConstruction
