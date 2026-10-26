import FaltingsRRHorizontalTensorPullbackNaturality
import FaltingsRRActualRestrictionMapNaturality

/-! SOURCE ONLY / UNCOMPILED. Monoidality of the very pullback-pasting maps
in the original support construction, derived from their section-normalized
composition law. No support tensor compatibility is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ThetaFamily
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Equality transport of the actual tensor pullback map. -/
theorem actualRRLineTensorPullback_congr
    {X Y : Scheme.{0}} {f g : Y ⟶ X} (h : f = g)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullbackCongr h).hom.app (sheafTensor M N) ≫
      (lineTensorPullbackIso g M N hM hN).hom =
    (lineTensorPullbackIso f M N hM hN).hom ≫
      sheafTensorMap ((Scheme.Modules.pullbackCongr h).hom.app M)
        ((Scheme.Modules.pullbackCongr h).hom.app N) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  subst g
  simp [Scheme.Modules.pullbackCongr]

/-- The same two-step tensor map appearing in the signed scalar receiver. -/
def actualRRDoubleTensorPullbackIso
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (sheafTensor M N)) ≅
    sheafTensor ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M))
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj N)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.pullback g).mapIso (lineTensorPullbackIso f M N hM hN) ≪≫
    lineTensorPullbackIso g _ _ (pullback_locallyRankOne f M hM)
      (pullback_locallyRankOne f N hN)

/-- Composition followed by a proved equality preserves the original tensor
comparison, without any associativity or pointwise compatibility premise. -/
theorem actualRRDoubleTensorPullback_compCongr
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (k : Z ⟶ X) (h : g ≫ f = k)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let ε :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h
    ε.hom.app (sheafTensor M N) ≫ (lineTensorPullbackIso k M N hM hN).hom =
      (actualRRDoubleTensorPullbackIso f g M N hM hN).hom ≫
        sheafTensorMap (ε.hom.app M) (ε.hom.app N) := by
  dsimp only
  rw [show (actualRRDoubleTensorPullbackIso f g M N hM hN).hom = _ from
    actualRRLineTensorPullback_comp f g M N hM hN]
  simp only [NatIso.trans_hom, NatTrans.comp_app, Iso.trans_hom,
    Iso.symm_hom, sheafTensorIso, Category.assoc, sheafTensorMap_comp]
  rw [reassoc_of% (actualRRLineTensorPullback_congr h M N hM hN)]
  simp only [Category.assoc, ← sheafTensorMap_comp, Iso.inv_hom_id_assoc]

/-- Any proved scheme square has the exact monoidal pasting map used in the
original coefficient comparison. This is proved for arbitrary line sheaves. -/
theorem actualRRDoubleTensorPullback_square
    {X Y Y' Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (f' : Y' ⟶ X) (g' : Z ⟶ Y') (h : g ≫ f = g' ≫ f')
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let η :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp g' f').symm
    η.hom.app (sheafTensor M N) ≫
      (actualRRDoubleTensorPullbackIso f' g' M N hM hN).hom =
    (actualRRDoubleTensorPullbackIso f g M N hM hN).hom ≫
      sheafTensorMap (η.hom.app M) (η.hom.app N) := by
  dsimp only
  rw [show (actualRRDoubleTensorPullbackIso f g M N hM hN).hom = _ from
    actualRRLineTensorPullback_comp f g M N hM hN]
  rw [show (actualRRDoubleTensorPullbackIso f' g' M N hM hN).hom = _ from
    actualRRLineTensorPullback_comp f' g' M N hM hN]
  simp only [NatIso.trans_hom, NatTrans.comp_app, NatIso.symm_hom,
    Iso.trans_hom, Iso.symm_hom, sheafTensorIso,
    Category.assoc, Iso.inv_hom_id_assoc, sheafTensorMap_comp]
  rw [reassoc_of% (actualRRLineTensorPullback_congr h M N hM hN)]
  simp only [Category.assoc, ← sheafTensorMap_comp, Iso.inv_hom_id_assoc]

section ActualSupport
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ) (M N : C.X.Modules)
  (hM : LocallyRankOne M) (hN : LocallyRankOne N)
local notation "p" => arithmeticComplexSupportFirst C σ E
local notation "i" => arithmeticComplexSupportInclusion C σ E
local notation "t" => complexFibreι C σ
local notation "R[" F "]" => (Scheme.Modules.pullback E.ι).obj F

/-- The exact arithmetic support coefficient comparison is monoidal. -/
theorem actualRRRestrictionCoefficient_tensor :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (arithmeticComplexSupportCoefficientIso C σ E (sheafTensor M N)).hom ≫
      (actualRRDoubleTensorPullbackIso t i M N hM hN).hom =
    (actualRRDoubleTensorPullbackIso E.ι p M N hM hN).hom ≫
      sheafTensorMap (arithmeticComplexSupportCoefficientIso C σ E M).hom
        (arithmeticComplexSupportCoefficientIso C σ E N).hom :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  actualRRDoubleTensorPullback_square E.ι p t i
    (arithmeticComplexSupportInclusion_first C σ E).symm M N hM hN

variable [IsIntegral E.D]
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local notation "q[" j "]" => (primeHorizontalOriginalPoint C E σ j).val
local notation "r[" j "]" => actualRRRestrictionSupportPoint C E σ j

/-- Literal E-fibre to original geometric-fibre comparison. It is a composite
of the two pre-existing coefficient/point comparisons, not a new choice. -/
def actualRRRestrictionFibreComparison (F : C.X.Modules) (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback r[j]).obj ((Scheme.Modules.pullback p).obj R[F]) ≅
      (Scheme.Modules.pullback q[j]).obj ((Scheme.Modules.pullback t).obj F) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.pullback r[j]).mapIso (arithmeticComplexSupportCoefficientIso C σ E F) ≪≫
    actualRRRestrictionPointComparison C E σ F j

/-- The actual support comparison carries the E-tensor map to the same
ambient double-pullback tensor map used by the finite06 signed datum. -/
theorem actualRRRestrictionFibreComparison_tensor (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (actualRRRestrictionFibreComparison C E σ (sheafTensor M N) j).hom ≫
      (actualRRDoubleTensorPullbackIso t q[j] M N hM hN).hom =
    (Scheme.Modules.pullback r[j]).map
        ((Scheme.Modules.pullback p).map (lineTensorPullbackIso E.ι M N hM hN).hom) ≫
      (actualRRDoubleTensorPullbackIso p r[j] R[M] R[N]
        (pullback_locallyRankOne E.ι M hM) (pullback_locallyRankOne E.ι N hN)).hom ≫
      sheafTensorMap (actualRRRestrictionFibreComparison C E σ M j).hom
        (actualRRRestrictionFibreComparison C E σ N j).hom := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hr : r[j] ≫ i = q[j] := by
    simpa only [actualRRRestrictionSupportPoint, Category.assoc] using
      primeHorizontalActualSupport_component C E σ j
  have hc := congrArg ((Scheme.Modules.pullback r[j]).map)
    (actualRRRestrictionCoefficient_tensor C E σ M N hM hN)
  have hn := actualRRLineTensorPullback_natural r[j]
    ((Scheme.Modules.pullback p).obj R[M]) ((Scheme.Modules.pullback p).obj R[N])
    ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback t).obj M))
    ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback t).obj N))
    (pullback_locallyRankOne p R[M] (pullback_locallyRankOne E.ι M hM))
    (pullback_locallyRankOne p R[N] (pullback_locallyRankOne E.ι N hN))
    (pullback_locallyRankOne i _ (pullback_locallyRankOne t M hM))
    (pullback_locallyRankOne i _ (pullback_locallyRankOne t N hN))
    (arithmeticComplexSupportCoefficientIso C σ E M).hom
    (arithmeticComplexSupportCoefficientIso C σ E N).hom
  have hp := actualRRDoubleTensorPullback_compCongr i r[j] q[j] hr
    ((Scheme.Modules.pullback t).obj M) ((Scheme.Modules.pullback t).obj N)
    (pullback_locallyRankOne t M hM) (pullback_locallyRankOne t N hN)
  have hnt := (Scheme.Modules.pullbackComp r[j] i ≪≫
      Scheme.Modules.pullbackCongr hr).hom.naturality (lineTensorPullbackIso t M N hM hN).hom
  simp only [actualRRRestrictionFibreComparison, actualRRRestrictionPointComparison,
    actualRRDoubleTensorPullbackIso, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, sheafTensorMap_comp] at *
  rw [← reassoc_of% hnt, reassoc_of% hp, reassoc_of% hc, reassoc_of% hn]
  simp only [Category.assoc, ← sheafTensorMap_comp]
end ActualSupport
end ArithCoh.Faltings.RiemannRochConstruction
