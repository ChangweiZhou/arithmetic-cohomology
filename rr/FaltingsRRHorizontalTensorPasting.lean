import FaltingsRRHorizontalTensorPullbackNaturality
import FaltingsRRActualRestrictionMapNaturality

/-! Monoidality of the very pullback-pasting maps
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
    (Scheme.Modules.pullbackCongr h).hom.app (sheafTensor M N) ≫
      (lineTensorPullbackIso g M N hM hN).hom =
    (lineTensorPullbackIso f M N hM hN).hom ≫
      sheafTensorMap ((Scheme.Modules.pullbackCongr h).hom.app M)
        ((Scheme.Modules.pullbackCongr h).hom.app N) := by
  subst g
  simp [Scheme.Modules.pullbackCongr]

/-- The same two-step tensor map appearing in the signed scalar receiver. -/
def actualRRDoubleTensorPullbackIso
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj (sheafTensor M N)) ≅
    sheafTensor ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M))
      ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj N)) :=
  (Scheme.Modules.pullback g).mapIso (lineTensorPullbackIso f M N hM hN) ≪≫
    lineTensorPullbackIso g _ _ (pullback_locallyRankOne f M hM)
      (pullback_locallyRankOne f N hN)

theorem actualRRDoubleTensorPullbackIso_eq
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    actualRRDoubleTensorPullbackIso f g M N hM hN =
      (Scheme.Modules.pullback g).mapIso (lineTensorPullbackIso f M N hM hN) ≪≫
        lineTensorPullbackIso g _ _ (pullback_locallyRankOne f M hM)
          (pullback_locallyRankOne f N hN) := rfl

/-- Composition followed by a proved equality preserves the original tensor
comparison, without any associativity or pointwise compatibility premise. -/
theorem actualRRDoubleTensorPullback_compCongr
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (k : Z ⟶ X) (h : g ≫ f = k)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    let ε := Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h
    ε.hom.app (sheafTensor M N) ≫ (lineTensorPullbackIso k M N hM hN).hom =
      (actualRRDoubleTensorPullbackIso f g M N hM hN).hom ≫
        sheafTensorMap (ε.hom.app M) (ε.hom.app N) := by
  dsimp only
  rw [show (actualRRDoubleTensorPullbackIso f g M N hM hN).hom = _ from
    actualRRLineTensorPullback_comp f g M N hM hN]
  simp only [NatTrans.comp_app, Iso.trans_hom, Iso.app_hom, Iso.app_inv,
    Iso.symm_hom, sheafTensorIso, Category.assoc, sheafTensorMap_comp]
  rw [actualRRLineTensorPullback_congr h M N hM hN]
  simp only [← sheafTensorMap_comp, Iso.inv_hom_id_app, Category.id_comp, Category.assoc]
  simp only [sheafTensorMap_comp, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- Reassociated composition of tensor maps. -/
private theorem actualRRSheafTensorMap_comp_assoc {X : Scheme.{0}}
    {F F' F'' G G' G'' H : X.Modules} (f : F ⟶ F') (f' : F' ⟶ F'') (g : G ⟶ G') (g' : G' ⟶ G'')
    (k : sheafTensor F'' G'' ⟶ H) :
    sheafTensorMap f g ≫ sheafTensorMap f' g' ≫ k = sheafTensorMap (f ≫ f') (g ≫ g') ≫ k := by
  rw [sheafTensorMap_comp, Category.assoc]

/-- Any proved scheme square has the exact monoidal pasting map used in the
original coefficient comparison. This is proved for arbitrary line sheaves. -/
theorem actualRRDoubleTensorPullback_square
    {X Y Y' Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (f' : Y' ⟶ X) (g' : Z ⟶ Y') (h : g ≫ f = g' ≫ f')
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    let η := Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h ≪≫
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
  simp only [NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    sheafTensorIso, Category.assoc, Iso.inv_hom_id_app_assoc, sheafTensorMap_comp]
  rw [reassoc_of% (actualRRLineTensorPullback_congr h M N hM hN)]
  rw [actualRRSheafTensorMap_comp_assoc ((Scheme.Modules.pullbackComp g f).inv.app M)
    ((Scheme.Modules.pullbackComp g f).hom.app M) ((Scheme.Modules.pullbackComp g f).inv.app N)
    ((Scheme.Modules.pullbackComp g f).hom.app N), Iso.inv_hom_id_app, Iso.inv_hom_id_app,
    sheafTensorMap_id, Category.id_comp]

/-- Generic pasting of a coefficient square with a point equality. -/
theorem actualRRDoubleTensorPullback_paste
    {X D F S P : Scheme.{0}} (ι : D ⟶ X) (p : S ⟶ D) (t : F ⟶ X) (i : S ⟶ F)
    (r : P ⟶ S) (q : P ⟶ F) (hs : p ≫ ι = i ≫ t) (hr : r ≫ i = q)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    let η := Scheme.Modules.pullbackComp p ι ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
      (Scheme.Modules.pullbackComp i t).symm
    let φ := fun G : X.Modules => (Scheme.Modules.pullback r).mapIso (η.app G) ≪≫
      ((Scheme.Modules.pullbackComp r i).app ((Scheme.Modules.pullback t).obj G) ≪≫
        (Scheme.Modules.pullbackCongr hr).app ((Scheme.Modules.pullback t).obj G))
    (φ (sheafTensor M N)).hom ≫ (actualRRDoubleTensorPullbackIso t q M N hM hN).hom =
    (Scheme.Modules.pullback r).map
        ((Scheme.Modules.pullback p).map (lineTensorPullbackIso ι M N hM hN).hom) ≫
      (actualRRDoubleTensorPullbackIso p r _ _
        (pullback_locallyRankOne ι M hM) (pullback_locallyRankOne ι N hN)).hom ≫
      sheafTensorMap (φ M).hom (φ N).hom := by
  intro η φ
  have hc : η.hom.app (sheafTensor M N) ≫ (actualRRDoubleTensorPullbackIso t i M N hM hN).hom =
      (actualRRDoubleTensorPullbackIso ι p M N hM hN).hom ≫
        sheafTensorMap (η.hom.app M) (η.hom.app N) :=
    actualRRDoubleTensorPullback_square ι p t i hs M N hM hN
  simp only [φ]
  clear_value η
  clear φ
  have hn := actualRRLineTensorPullback_natural r
    ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback ι).obj M))
    ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback ι).obj N))
    ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback t).obj M))
    ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback t).obj N))
    (pullback_locallyRankOne p _ (pullback_locallyRankOne ι M hM))
    (pullback_locallyRankOne p _ (pullback_locallyRankOne ι N hN))
    (pullback_locallyRankOne i _ (pullback_locallyRankOne t M hM))
    (pullback_locallyRankOne i _ (pullback_locallyRankOne t N hN))
    (η.hom.app M) (η.hom.app N)
  have hp := actualRRDoubleTensorPullback_compCongr i r q hr
    ((Scheme.Modules.pullback t).obj M) ((Scheme.Modules.pullback t).obj N)
    (pullback_locallyRankOne t M hM) (pullback_locallyRankOne t N hN)
  have hnt := (Scheme.Modules.pullbackComp r i ≪≫
      Scheme.Modules.pullbackCongr hr).hom.naturality (lineTensorPullbackIso t M N hM hN).hom
  simp only [actualRRDoubleTensorPullbackIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc, sheafTensorMap_comp] at *
  rw [← reassoc_of% hnt, hp,
    ← (Scheme.Modules.pullback r).map_comp_assoc, ← (Scheme.Modules.pullback r).map_comp_assoc]
  simp only [Category.assoc]
  rw [hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]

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
    (arithmeticComplexSupportCoefficientIso C σ E (sheafTensor M N)).hom ≫
      (actualRRDoubleTensorPullbackIso t i M N hM hN).hom =
    (actualRRDoubleTensorPullbackIso E.ι p M N hM hN).hom ≫
      sheafTensorMap (arithmeticComplexSupportCoefficientIso C σ E M).hom
        (arithmeticComplexSupportCoefficientIso C σ E N).hom :=
  actualRRDoubleTensorPullback_square E.ι p t i
    (arithmeticComplexSupportPullbackIso._proof_1 C σ E) M N hM hN

variable [IsIntegral E.D]
attribute [local instance] coordinateAlgebra
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instFiniteDimensionalPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instIsSeparablePrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
local notation "J" =>
  @primeHorizontalPointIndex K (primeHorizontalGenericField C E) _ _ _ σ.toAlgebra
local notation "q[" j "]" => (primeHorizontalOriginalPoint C E σ j).val
local notation "r[" j "]" => actualRRRestrictionSupportPoint C E σ j

/-- Literal E-fibre to original geometric-fibre comparison. It is a composite
of the two pre-existing coefficient/point comparisons, not a new choice. -/
def actualRRRestrictionFibreComparison (F : C.X.Modules) (j : J) :
    (Scheme.Modules.pullback r[j]).obj ((Scheme.Modules.pullback p).obj R[F]) ≅
      (Scheme.Modules.pullback q[j]).obj ((Scheme.Modules.pullback t).obj F) :=
  (Scheme.Modules.pullback r[j]).mapIso (arithmeticComplexSupportCoefficientIso C σ E F) ≪≫
    actualRRRestrictionPointComparison C E σ F j

theorem actualRRRestrictionFibreComparison_eq (F : C.X.Modules) (j : J) :
    actualRRRestrictionFibreComparison C E σ F j =
      (Scheme.Modules.pullback r[j]).mapIso
        ((Scheme.Modules.pullbackComp p E.ι ≪≫
          Scheme.Modules.pullbackCongr (arithmeticComplexSupportPullbackIso._proof_1 C σ E) ≪≫
          (Scheme.Modules.pullbackComp i t).symm).app F) ≪≫
      ((Scheme.Modules.pullbackComp r[j] i).app ((Scheme.Modules.pullback t).obj F) ≪≫
        (Scheme.Modules.pullbackCongr (actualRRRestrictionPointEvaluation._proof_5 C E σ j)).app
          ((Scheme.Modules.pullback t).obj F)) := rfl

/-- The actual support comparison carries the E-tensor map to the same
ambient double-pullback tensor map used by the finite06 signed datum. -/
theorem actualRRRestrictionFibreComparison_tensor (j : J) :
    (actualRRRestrictionFibreComparison C E σ (sheafTensor M N) j).hom ≫
      (actualRRDoubleTensorPullbackIso t q[j] M N hM hN).hom =
    (Scheme.Modules.pullback r[j]).map
        ((Scheme.Modules.pullback p).map (lineTensorPullbackIso E.ι M N hM hN).hom) ≫
      (actualRRDoubleTensorPullbackIso p r[j] R[M] R[N]
        (pullback_locallyRankOne E.ι M hM) (pullback_locallyRankOne E.ι N hN)).hom ≫
      sheafTensorMap (actualRRRestrictionFibreComparison C E σ M j).hom
        (actualRRRestrictionFibreComparison C E σ N j).hom := by
  rw [actualRRRestrictionFibreComparison_eq, actualRRRestrictionFibreComparison_eq,
    actualRRRestrictionFibreComparison_eq]
  exact actualRRDoubleTensorPullback_paste E.ι p t i r[j] q[j]
    (arithmeticComplexSupportPullbackIso._proof_1 C σ E)
    (actualRRRestrictionPointEvaluation._proof_5 C E σ j) M N hM hN
end ActualSupport
end ArithCoh.Faltings.RiemannRochConstruction
