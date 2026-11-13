import FaltingsRRHorizontalTensorSameFunctional
import FaltingsRRHorizontalNormTensorSheafMaps
import FaltingsRRActualFiniteSignedPointGreenNorm
import RequestProject.Archimedean.OriginalConormalFrameRefinement

/-! SOURCE ONLY / UNCOMPILED. Pointwise actual tensor application of the SAME
ideal functional. All coordinates remain the original finite06 coordinates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct Classical
local macro "pointScalarTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pointScalarReceiver%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "p" => arithmeticComplexSupportFirst C σ E
local notation "t" => complexFibreι C σ
local notation "r[" j "]" => actualRRRestrictionSupportPoint C E σ j
local notation "q[" j "]" => primeHorizontalOriginalPoint C E σ j
local notation "R[" N "]" => (Scheme.Modules.pullback E.ι).obj N
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "F[" N "," j "]" => GeometricComplexPointFibre (complexLine C σ N) q[j].val
local notation "Z[" N "," j "]" =>
  GeometricComplexPointFibre ((Scheme.Modules.pullback p).obj R[N]) r[j]
local notation "η[" N "," j "]" => actualRRRestrictionFibreComparison C E σ N j

/-- Original coordinates pulled back along only the original support-fibre
comparison, with no choice or normalization of a metric frame. -/
def actualRRRestrictionEPointCoordinate (N : C.X.Modules) (j : J)
    (e : F[N,j] ≃ₗ[ℂ] ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Z[N,j] ≃ₗ[ℂ] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((G).mapIso η[N,j]).toLinearEquiv.trans e

/-- A useful uncurried form of the already proved actual point map. -/
theorem actualRRRestrictionPointMap_fibreComparison
    (N M : C.X.Modules) (a : R[N] ⟶ R[M]) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointMap C E σ N M a j =
      ((G).map (η[N,j].inv ≫
        (Scheme.Modules.pullback r[j]).map ((Scheme.Modules.pullback p).map a) ≫
        η[M,j].hom)).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [actualRRRestrictionPointMap, actualRRRestrictionComplexSheafMap,
    actualRRRestrictionFibreComparison, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

/-- Applied form of `actualRRRestrictionPointMap_fibreComparison`. -/
theorem actualRRRestrictionPointMap_apply
    (N M : C.X.Modules) (a : R[N] ⟶ R[M]) (j : J) (y : F[N,j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointMap C E σ N M a j y =
      (G).map (η[N,j].inv ≫ (Scheme.Modules.pullback r[j]).map
        ((Scheme.Modules.pullback p).map a) ≫ η[M,j].hom) y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [actualRRRestrictionPointMap_fibreComparison]
  rfl

private theorem actualRRPullbackCongr_unit {X Z : Scheme.{0}} {k k' : Z ⟶ X} (h : k = k') :
    (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (pullbackUnitIso k').hom = (pullbackUnitIso k).hom := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- Pasting a proved scheme square preserves the actual unit pullbacks. -/
private theorem actualRRDoublePullback_unit_square
    {X Y Y' Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (f' : Y' ⟶ X) (g' : Z ⟶ Y') (h : g ≫ f = g' ≫ f') :
    (Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp g' f').symm).hom.app
        (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pullback g').map (pullbackUnitIso f').hom ≫
      (pullbackUnitIso g').hom =
    (Scheme.Modules.pullback g).map (pullbackUnitIso f).hom ≫
      (pullbackUnitIso g).hom := by
  rw [← originalPullbackUnitIso_comp g' f', Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [actualRRPullbackCongr_unit h, originalPullbackUnitIso_comp]

/-- Abstract form of the support-fibre unit normalization: every scheme,
morphism and coefficient object is a variable, so nothing is unfolded. -/
private theorem actualRRSupportFibre_unit_generic
    {X D Xc S P : Scheme.{0}} (ιD : D ⟶ X) (pD : S ⟶ D) (iS : S ⟶ Xc)
    (W : Xc.Modules) (φW : W ⟶ SheafOfModules.unit Xc.ringCatSheaf)
    (α : (Scheme.Modules.pullback pD).obj
        ((Scheme.Modules.pullback ιD).obj (SheafOfModules.unit X.ringCatSheaf)) ≅
      (Scheme.Modules.pullback iS).obj W)
    (hα : α.hom ≫ (Scheme.Modules.pullback iS).map φW ≫ (pullbackUnitIso iS).hom =
      (Scheme.Modules.pullback pD).map (pullbackUnitIso ιD).hom ≫ (pullbackUnitIso pD).hom)
    (rP : P ⟶ S) (qP : P ⟶ Xc) (hrP : rP ≫ iS = qP) :
    ((Scheme.Modules.pullback rP).mapIso α ≪≫
      (Scheme.Modules.pullbackComp rP iS).app W ≪≫
      (Scheme.Modules.pullbackCongr hrP).app W).hom ≫
      (Scheme.Modules.pullback qP).map φW ≫ (pullbackUnitIso qP).hom =
    (Scheme.Modules.pullback rP).map
      ((Scheme.Modules.pullback pD).map (pullbackUnitIso ιD).hom) ≫
      (Scheme.Modules.pullback rP).map (pullbackUnitIso pD).hom ≫
      (pullbackUnitIso rP).hom := by
  have e1 := (Scheme.Modules.pullbackCongr hrP).hom.naturality φW
  have e2 := (Scheme.Modules.pullbackComp rP iS).hom.naturality φW
  simp only [Functor.comp_map] at e2
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [← reassoc_of% e1, actualRRPullbackCongr_unit hrP, ← reassoc_of% e2,
    originalPullbackUnitIso_comp]
  simp only [← Functor.map_comp_assoc, Category.assoc]
  rw [hα]

/-- The exact support-fibre comparison preserves the original arithmetic
unit coordinate. This includes the E unit comparison, not an ambient basis. -/
theorem actualRRRestrictionFibreComparison_unit (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    η[SheafOfModules.unit C.X.ringCatSheaf,j].hom ≫
      (Scheme.Modules.pullback q[j].val).map (pullbackUnitIso t).hom ≫
      (pullbackUnitIso q[j].val).hom =
    (Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback p).map (pullbackUnitIso E.ι).hom) ≫
      (Scheme.Modules.pullback r[j]).map (pullbackUnitIso p).hom ≫
      (pullbackUnitIso r[j]).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hr : r[j] ≫ arithmeticComplexSupportInclusion C σ E = q[j].val := by
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C E σ j
  have hη : η[(SheafOfModules.unit C.X.ringCatSheaf),j] =
      (Scheme.Modules.pullback r[j]).mapIso (arithmeticComplexSupportCoefficientIso C σ E (SheafOfModules.unit C.X.ringCatSheaf)) ≪≫
      (Scheme.Modules.pullbackComp r[j] (arithmeticComplexSupportInclusion C σ E)).app
          (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) ≪≫
        (Scheme.Modules.pullbackCongr hr).app (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) := rfl
  rw [hη]
  have hcoef : arithmeticComplexSupportCoefficientIso C σ E (SheafOfModules.unit C.X.ringCatSheaf) =
    ((Scheme.Modules.pullbackComp p E.ι ≪≫
      Scheme.Modules.pullbackCongr (arithmeticComplexSupportInclusion_first C σ E).symm ≪≫
      (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E) t).symm).app
        (SheafOfModules.unit C.X.ringCatSheaf)) := rfl
  rw [hcoef]
  unfold complexLine
  have hc := actualRRDoublePullback_unit_square E.ι p t
    (arithmeticComplexSupportInclusion C σ E)
    (arithmeticComplexSupportInclusion_first C σ E).symm
  exact actualRRSupportFibre_unit_generic E.ι p (arithmeticComplexSupportInclusion C σ E)
    ((Scheme.Modules.pullback t).obj (SheafOfModules.unit C.X.ringCatSheaf)) (pullbackUnitIso t).hom
    ((Scheme.Modules.pullbackComp p E.ι ≪≫
      Scheme.Modules.pullbackCongr (arithmeticComplexSupportInclusion_first C σ E).symm ≪≫
      (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E) t).symm).app
        (SheafOfModules.unit C.X.ringCatSheaf))
    hc r[j] q[j].val hr

/-- Abstract coordinate form: an actual morphism compatible with the two unit
normalizations carries one unit coordinate to the other. -/
private theorem actualRRUnitCoordinate_generic {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (f' : Y' ⟶ X') (q' : Spec (CommRingCat.of ℂ) ⟶ Y')
    (a : (Scheme.Modules.pullback q').obj
        ((Scheme.Modules.pullback f').obj (SheafOfModules.unit X'.ringCatSheaf)) ⟶
      (Scheme.Modules.pullback q).obj
        ((Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf)))
    (h : a ≫ (Scheme.Modules.pullback q).map (pullbackUnitIso f).hom ≫
        (pullbackUnitIso q).hom =
      (Scheme.Modules.pullback q').map (pullbackUnitIso f').hom ≫ (pullbackUnitIso q').hom)
    (z : GeometricComplexPointFibre ((Scheme.Modules.pullback f').obj
      (SheafOfModules.unit X'.ringCatSheaf)) q') :
    actualRRDoublePullbackUnitCoordinate f q
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map a z) =
      actualRRDoublePullbackUnitCoordinate f' q' z := by
  have hx := congrArg (fun b => geometricComplexUnitFibreIso.hom
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map b z)) h
  simpa only [actualRRDoublePullbackUnitCoordinate, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, ConcreteCategory.comp_apply] using hx

/-- Coordinate form of that unit normalization on the literal E unit fibre. -/
theorem actualRRRestrictionFibreComparison_unitCoordinate (j : J)
    (z : GeometricComplexPointFibre ((Scheme.Modules.pullback p).obj
      (SheafOfModules.unit E.D.ringCatSheaf)) r[j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDoublePullbackUnitCoordinate t q[j].val
      ((G).map η[SheafOfModules.unit C.X.ringCatSheaf,j].hom
        ((G).map ((Scheme.Modules.pullback r[j]).map
          ((Scheme.Modules.pullback p).map (pullbackUnitIso E.ι).inv)) z)) =
      actualRRDoublePullbackUnitCoordinate p r[j] z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hu := actualRRRestrictionFibreComparison_unit C E σ j
  have h : (Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback p).map (pullbackUnitIso E.ι).inv) ≫
      η[SheafOfModules.unit C.X.ringCatSheaf,j].hom ≫
      (Scheme.Modules.pullback q[j].val).map (pullbackUnitIso t).hom ≫
      (pullbackUnitIso q[j].val).hom =
    (Scheme.Modules.pullback r[j]).map (pullbackUnitIso p).hom ≫
      (pullbackUnitIso r[j]).hom := by
    rw [hu]
    simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hx := actualRRUnitCoordinate_generic t q[j].val p r[j]
    ((Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback p).map (pullbackUnitIso E.ι).inv) ≫
      η[SheafOfModules.unit C.X.ringCatSheaf,j].hom)
    (by simpa only [Category.assoc] using h) z
  rw [Functor.map_comp, ConcreteCategory.comp_apply] at hx
  exact hx

/-- Unfolding of the literal scalar receiver at one vector; generic, so the
definitional unfolding is cheap. -/
private theorem actualRRReceiver_apply_generic {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q ≃ₗ[ℂ] ℂ)
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj M)))]
    [IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj N)))]
    (z : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj (sheafTensor M N)) q) :
    (pointScalarReceiver% actualRRLiteralTensorPointCoordinates_receiver) f q M N hM hN eM eN z =
      TensorProduct.lid ℂ ℂ (TensorProduct.congr eM eN
        ((specGammaTensorIso _ _ eM eN).hom
          ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
            (actualRRDoubleTensorPullbackIso f q M N hM hN).hom z))) := rfl

/-- Generic form of the tensor coordinate comparison: every scheme, morphism,
line and comparison iso is a variable. -/
private theorem actualRRTensorCoordinate_compare_generic
    {X D Y Y' : Scheme.{0}} (ι : D ⟶ X) (f : Y ⟶ D) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (f' : Y' ⟶ X) (q' : Spec (CommRingCat.of ℂ) ⟶ Y')
    (L M : X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (ηL : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback ι).obj L)) ≅
      (Scheme.Modules.pullback q').obj ((Scheme.Modules.pullback f').obj L))
    (ηM : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback ι).obj M)) ≅
      (Scheme.Modules.pullback q').obj ((Scheme.Modules.pullback f').obj M))
    (ηT : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback ι).obj (sheafTensor L M))) ≅
      (Scheme.Modules.pullback q').obj ((Scheme.Modules.pullback f').obj (sheafTensor L M)))
    (hT : ηT.hom ≫ (actualRRDoubleTensorPullbackIso f' q' L M hL hM).hom =
      (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullback f).map (lineTensorPullbackIso ι L M hL hM).hom) ≫
        (actualRRDoubleTensorPullbackIso f q ((Scheme.Modules.pullback ι).obj L)
          ((Scheme.Modules.pullback ι).obj M)
          (pullback_locallyRankOne ι L hL) (pullback_locallyRankOne ι M hM)).hom ≫
        sheafTensorMap ηL.hom ηM.hom)
    (eL : GeometricComplexPointFibre ((Scheme.Modules.pullback f').obj L) q' ≃ₗ[ℂ] ℂ)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f').obj M) q' ≃ₗ[ℂ] ℂ)
    (z : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback ι).obj (sheafTensor L M))) q) :
    (pointScalarReceiver% actualRRLiteralTensorPointCoordinates_receiver)
      f q ((Scheme.Modules.pullback ι).obj L) ((Scheme.Modules.pullback ι).obj M)
        (pullback_locallyRankOne ι L hL) (pullback_locallyRankOne ι M hM)
        (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηL).toLinearEquiv.trans eL)
        (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηM).toLinearEquiv.trans eM)
        ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map ((Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullback f).map (lineTensorPullbackIso ι L M hL hM).hom)) z) =
    (pointScalarReceiver% actualRRLiteralTensorPointCoordinates_receiver)
      f' q' L M hL hM eL eM ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map ηT.hom z) := by
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback ι).obj L)))) :=
    (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f _
        (pullback_locallyRankOne ι L hL)))
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pullback ι).obj M)))) :=
    (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f _
        (pullback_locallyRankOne ι M hM)))
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q').obj ((Scheme.Modules.pullback f').obj L))) :=
    (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q' _ (pullback_locallyRankOne f' L hL))
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q').obj ((Scheme.Modules.pullback f').obj M))) :=
    (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q' _ (pullback_locallyRankOne f' M hM))
  rw [actualRRReceiver_apply_generic, actualRRReceiver_apply_generic]
  have hc := congrArg (fun a => (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map a z) hT
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
  rw [hc, actualRRSpecGammaTensor_natural _ _ _ _
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηL).toLinearEquiv.trans eL)
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηM).toLinearEquiv.trans eM)
    eL eM ηL.hom ηM.hom]
  congr 1
  have ht : ∀ w, (TensorProduct.congr
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηL).toLinearEquiv.trans eL)
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso ηM).toLinearEquiv.trans eM)) w =
      (TensorProduct.congr eL eM)
        (TensorProduct.map ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map ηL.hom).hom
          ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map ηM.hom).hom w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  exact ht _

/-- The tensor coordinate computed on E is literally the stored arithmetic
point tensor coordinate, through the proved support tensor pasting square. -/
theorem actualRRRestrictionTensorPointCoordinate_compare
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (j : J) (eL : F[L,j] ≃ₗ[ℂ] ℂ) (eM : F[M,j] ≃ₗ[ℂ] ℂ)
    (z : Z[sheafTensor L M,j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointScalarReceiver% actualRRLiteralTensorPointCoordinates_receiver)
      p r[j] R[L] R[M] (pullback_locallyRankOne E.ι L hL)
        (pullback_locallyRankOne E.ι M hM)
        (actualRRRestrictionEPointCoordinate C E σ L j eL)
        (actualRRRestrictionEPointCoordinate C E σ M j eM)
        ((G).map ((Scheme.Modules.pullback r[j]).map
          ((Scheme.Modules.pullback p).map (lineTensorPullbackIso E.ι L M hL hM).hom)) z) =
    (pointScalarTensor% actualRRArithmeticTensorPointCoordinates) C σ q[j] L M hL hM eL eM
      ((G).map η[sheafTensor L M,j].hom z) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : actualRRRestrictionEPointCoordinate C E σ L j eL =
      ((G).mapIso η[L,j]).toLinearEquiv.trans eL := rfl
  have hB : actualRRRestrictionEPointCoordinate C E σ M j eM =
      ((G).mapIso η[M,j]).toLinearEquiv.trans eM := rfl
  have hR : (pointScalarTensor% actualRRArithmeticTensorPointCoordinates) C σ q[j] L M hL hM
      eL eM = (pointScalarReceiver% actualRRLiteralTensorPointCoordinates_receiver)
        t q[j].val L M hL hM eL eM := rfl
  rw [hA, hB, hR]
  exact actualRRTensorCoordinate_compare_generic E.ι p r[j] t q[j].val L M hL hM
    η[L,j] η[M,j] η[sheafTensor L M,j]
    (actualRRRestrictionFibreComparison_tensor C E σ L M hL hM j) eL eM z

/-- Exact scalar of the SAME chosen ideal map in the original point coordinate. -/
def actualRRNormTensorPointScalar
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (j : J) (eM : F[M,j] ≃ₗ[ℂ] ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  actualRRDoublePullbackFunctionalScalar p r[j] R[M]
    (actualRRRestrictionEPointCoordinate C E σ M j eM)
    (actualRRNormTensorRightSheafMap C E L M hL hM)

/-- The right-map equation on the original E unit fibre. Its source is the
original geometric M fibre through the fixed support comparison. -/
theorem actualRRNormTensorRightEPoint_scalar
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (j : J) (eM : F[M,j] ≃ₗ[ℂ] ℂ) (y : F[M,j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDoublePullbackUnitCoordinate p r[j]
      ((G).map ((Scheme.Modules.pullback r[j]).map ((Scheme.Modules.pullback p).map
        (actualRRNormTensorRightSheafMap C E L M hL hM)))
        (((G).mapIso η[M,j]).inv y)) =
    actualRRNormTensorPointScalar C E σ L M hL hM j eM * eM y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a : F[M,j] →ₗ[ℂ] ℂ :=
    (actualRRDoublePullbackUnitCoordinate p r[j]).toLinearMap ∘ₗ
      ((G).map ((Scheme.Modules.pullback r[j]).map ((Scheme.Modules.pullback p).map
        (actualRRNormTensorRightSheafMap C E L M hL hM)))).hom ∘ₗ
      ((G).mapIso η[M,j]).inv.hom
  have hy : y = eM y • eM.symm 1 := by
    apply eM.injective
    simp only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have ha : a (eM.symm 1) = actualRRNormTensorPointScalar C E σ L M hL hM j eM := rfl
  change a y = _
  calc
    a y = a (eM y • eM.symm 1) := congrArg a hy
    _ = eM y * a (eM.symm 1) := a.map_smul _ _
    _ = _ := by rw [ha, mul_comm]

/-- The right-map point equation in the ORIGINAL ambient unit coordinate,
with its HR0 source/target still the original M restriction and O_E. -/
theorem actualRRNormTensorRightPoint_scalar
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (j : J) (eM : F[M,j] ≃ₗ[ℂ] ℂ) (y : F[M,j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRDoublePullbackUnitCoordinate t q[j].val
      (actualRRRestrictionPointMap C E σ M (SheafOfModules.unit C.X.ringCatSheaf)
        (actualRRNormTensorRightSheafMap C E L M hL hM ≫
          (pullbackUnitIso E.ι).inv) j y) =
    actualRRNormTensorPointScalar C E σ L M hL hM j eM * eM y := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Eq.trans ?_ ((actualRRRestrictionFibreComparison_unitCoordinate C E σ j
    ((G).map ((Scheme.Modules.pullback r[j]).map ((Scheme.Modules.pullback p).map
      (actualRRNormTensorRightSheafMap C E L M hL hM))) (((G).mapIso η[M,j]).inv y))).trans
    (actualRRNormTensorRightEPoint_scalar C E σ L M hL hM j eM y))
  refine congrArg (actualRRDoublePullbackUnitCoordinate t q[j].val) ?_
  rw [actualRRRestrictionPointMap_apply]
  simp only [Functor.map_comp, ConcreteCategory.comp_apply, Functor.mapIso_inv]

/-- The product-map point equation, on the actual original geometric fibre.
The right side is exactly the coordinate stored by finite06 tensor recursion. -/
theorem actualRRNormTensorProductPoint_scalar
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (j : J) (eL : F[L,j] ≃ₗ[ℂ] ℂ) (eM : F[M,j] ≃ₗ[ℂ] ℂ)
    (z : F[sheafTensor L M,j]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    eL (actualRRRestrictionPointMap C E σ (sheafTensor L M) L
      (actualRRNormTensorProductSheafMap C E L M hL hM) j z) =
    actualRRNormTensorPointScalar C E σ L M hL hM j eM *
      (pointScalarTensor% actualRRArithmeticTensorPointCoordinates)
        C σ q[j] L M hL hM eL eM z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let zE := ((G).mapIso η[sheafTensor L M,j]).inv z
  let zT := (G).map ((Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback p).map (lineTensorPullbackIso E.ι L M hL hM).hom)) zE
  have hs := actualRRDoublePullbackTensor_sameFunctional p r[j] R[L] R[M]
    (pullback_locallyRankOne E.ι L hL) (pullback_locallyRankOne E.ι M hM)
    (actualRRRestrictionEPointCoordinate C E σ L j eL)
    (actualRRRestrictionEPointCoordinate C E σ M j eM)
    (actualRRNormTensorRightSheafMap C E L M hL hM) zT
  have hc := actualRRRestrictionTensorPointCoordinate_compare C E σ L M hL hM j eL eM zE
  have hz : (G).map η[sheafTensor L M,j].hom zE = z :=
    Iso.inv_hom_id_apply ((G).mapIso η[sheafTensor L M,j]) z
  rw [hc, hz] at hs
  refine Eq.trans ?_ hs
  have hA : actualRRRestrictionEPointCoordinate C E σ L j eL =
      ((G).mapIso η[L,j]).toLinearEquiv.trans eL := rfl
  rw [hA, LinearEquiv.trans_apply]
  refine congrArg eL ?_
  rw [actualRRRestrictionPointMap_apply, Iso.toLinearEquiv_apply]
  simp only [actualRRNormTensorProductSheafMap, zT, zE, Functor.map_comp,
    ConcreteCategory.comp_apply, Functor.mapIso_inv, Functor.mapIso_hom]
end ArithCoh.Faltings.RiemannRochConstruction
