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

/-- Pasting a proved scheme square preserves the actual unit pullbacks. -/
private theorem actualRRDoublePullback_unit_square
    {X Y Y' Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (f' : Y' ⟶ X) (g' : Z ⟶ Y') (h : g ≫ f = g' ≫ f') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let η :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp g' f').symm
    η.hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pullback g').map (pullbackUnitIso f').hom ≫
      (pullbackUnitIso g').hom =
    (Scheme.Modules.pullback g).map (pullbackUnitIso f).hom ≫
      (pullbackUnitIso g).hom := by
  have hh : (Scheme.Modules.pullbackCongr h).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (pullbackUnitIso (g' ≫ f')).hom = (pullbackUnitIso (g ≫ f)).hom := by
    generalize hk : g ≫ f = k at h ⊢
    generalize hk' : g' ≫ f' = k' at h ⊢
    subst k'
    simp [Scheme.Modules.pullbackCongr]
  dsimp only
  rw [← originalPullbackUnitIso_comp g' f']
  simp only [NatIso.trans_hom, NatTrans.comp_app, NatIso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [hh, originalPullbackUnitIso_comp]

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
  let i := arithmeticComplexSupportInclusion C σ E
  have hr : r[j] ≫ i = q[j].val := by
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C E σ j
  let ε := Scheme.Modules.pullbackComp r[j] i ≪≫ Scheme.Modules.pullbackCongr hr
  have hn := ε.hom.naturality (pullbackUnitIso t).hom
  have hc := actualRRDoublePullback_unit_square E.ι p t i
    (arithmeticComplexSupportInclusion_first C σ E).symm
  change (arithmeticComplexSupportCoefficientIso C σ E
      (SheafOfModules.unit C.X.ringCatSheaf)).hom ≫
      (Scheme.Modules.pullback i).map (pullbackUnitIso t).hom ≫
      (pullbackUnitIso i).hom = _ at hc
  have hu : ε.hom.app (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) ≫
      (pullbackUnitIso q[j].val).hom =
    (Scheme.Modules.pullback r[j]).map (pullbackUnitIso i).hom ≫
      (pullbackUnitIso r[j]).hom := by
    have hh : (Scheme.Modules.pullbackCongr hr).hom.app
        (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) ≫
        (pullbackUnitIso q[j].val).hom = (pullbackUnitIso (r[j] ≫ i)).hom := by
      generalize hk : r[j] ≫ i = k at hr ⊢
      generalize hk' : q[j].val = k' at hr ⊢
      subst k'
      simp [Scheme.Modules.pullbackCongr]
    change (Scheme.Modules.pullbackComp r[j] i).hom.app _ ≫ _ = _
    rw [Category.assoc, hh, originalPullbackUnitIso_comp]
  change (Scheme.Modules.pullback r[j]).map
      (arithmeticComplexSupportCoefficientIso C σ E _).hom ≫
    ε.hom.app ((Scheme.Modules.pullback t).obj _) ≫
      (Scheme.Modules.pullback q[j].val).map (pullbackUnitIso t).hom ≫
      (pullbackUnitIso q[j].val).hom = _
  have hc' := congrArg ((Scheme.Modules.pullback r[j]).map) hc
  simp only [Functor.map_comp, Category.assoc] at hc'
  simp only [Category.assoc]
  rw [← reassoc_of% hn, hu, reassoc_of% hc']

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
    simp only [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Functor.map_id, Category.id_comp]
  have hx := congrArg (fun a => geometricComplexUnitFibreIso.hom ((G).map a z)) h
  simpa only [actualRRDoublePullbackUnitCoordinate, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, ConcreteCategory.comp_apply] using hx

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
  let A := (Scheme.Modules.pullback r[j]).obj ((Scheme.Modules.pullback p).obj R[L])
  let B := (Scheme.Modules.pullback r[j]).obj ((Scheme.Modules.pullback p).obj R[M])
  let A' := (Scheme.Modules.pullback q[j].val).obj ((Scheme.Modules.pullback t).obj L)
  let B' := (Scheme.Modules.pullback q[j].val).obj ((Scheme.Modules.pullback t).obj M)
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A) := (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) A
    (pullback_locallyRankOne r[j] _ (pullback_locallyRankOne p _
      (pullback_locallyRankOne E.ι L hL)))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B) := (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) B
    (pullback_locallyRankOne r[j] _ (pullback_locallyRankOne p _
      (pullback_locallyRankOne E.ι M hM)))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A') := (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) A'
    (pullback_locallyRankOne q[j].val _ (pullback_locallyRankOne t L hL))
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B') := (pointScalarReceiver% actualRRLocallyRankOneCounit_receiver) B'
    (pullback_locallyRankOne q[j].val _ (pullback_locallyRankOne t M hM))
  let eA := actualRRRestrictionEPointCoordinate C E σ L j eL
  let eB := actualRRRestrictionEPointCoordinate C E σ M j eM
  let v := (G).map ((Scheme.Modules.pullback r[j]).map
      ((Scheme.Modules.pullback p).map (lineTensorPullbackIso E.ι L M hL hM).hom) ≫
    (actualRRDoubleTensorPullbackIso p r[j] R[L] R[M]
      (pullback_locallyRankOne E.ι L hL) (pullback_locallyRankOne E.ι M hM)).hom) z
  have h := actualRRSpecGammaTensor_natural A B A' B' eA eB eL eM
    η[L,j].hom η[M,j].hom v
  have hc := congrArg (fun a => (G).map a z)
    (actualRRRestrictionFibreComparison_tensor C E σ L M hL hM j)
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hc
  change (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr eA eB)
      ((specGammaTensorIso A B eA eB).hom v)) = _
  rw [show (pointScalarTensor% actualRRArithmeticTensorPointCoordinates)
      C σ q[j] L M hL hM eL eM ((G).map η[sheafTensor L M,j].hom z) =
    (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr eL eM)
      ((specGammaTensorIso A' B' eL eM).hom
        ((G).map (sheafTensorMap η[L,j].hom η[M,j].hom) v))) from by
      change _ = _
      rw [← hc]
      rfl]
  rw [h]
  congr 1
  change (TensorProduct.congr eA eB) _ =
    (TensorProduct.congr eL eM)
      (TensorProduct.map ((G).map η[L,j].hom).hom ((G).map η[M,j].hom).hom _)
  have ht : ∀ w, (TensorProduct.congr eA eB) w =
      (TensorProduct.congr eL eM)
        (TensorProduct.map ((G).map η[L,j].hom).hom ((G).map η[M,j].hom).hom w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  exact ht _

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
  rw [actualRRRestrictionPointMap_fibreComparison]
  simp only [Functor.map_comp, ModuleCat.comp_apply, ConcreteCategory.comp_apply]
  rw [actualRRRestrictionFibreComparison_unitCoordinate]
  exact actualRRNormTensorRightEPoint_scalar C E σ L M hL hM j eM y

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
  rw [hc] at hs
  simpa only [actualRRNormTensorPointScalar, actualRRRestrictionEPointCoordinate,
    actualRRRestrictionPointMap_fibreComparison, actualRRNormTensorProductSheafMap,
    zE, zT, LinearEquiv.trans_apply, Functor.map_comp, Functor.mapIso_hom,
    Functor.mapIso_inv, ConcreteCategory.comp_apply, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply, Iso.hom_inv_id_apply, Category.assoc] using hs
end ArithCoh.Faltings.RiemannRochConstruction
