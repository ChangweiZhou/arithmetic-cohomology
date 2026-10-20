import ActualOriginalAllLogDiagramVerticesLocalizationGroups
import ActualOriginalAllLogDiagramVerticesGlobalKummer
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Actual global-constant Kummer localization into the native p-adic closure

IUT I Example5.1(i),(v), II4.7(i),(iii)/4.8. This restricts the ALREADY
constructed core FUNCTION-closure map to its genuine algebraic constants,
then factors it through the SAME local arithmetic constant embedding. The
factorization is forced by algebraicity and algebraic closedness, not chosen
independently from the core localization. It is not point evaluation of a
function field. The actual arithmetic-action square follows from both pinned
source restriction squares. No all-log/Lambda/Ind3 or E1/E2 is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v z w
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationConstants
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers ActualOriginalAllLogDiagramVerticesCoric
open ActualOriginalAllLogDiagramVerticesGlobalKummer
open ActualOriginalAllLogDiagramVerticesLocalizationFields
open ActualOriginalAllLogDiagramVerticesLocalizationGroups
open scoped TensorProduct

section TensorConstants
variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra A C]
/-- Literal tensor scalar square, before specializing the actual subfield instances. -/
theorem tensorScalar (b : A ⊗[R] B ≃ₐ[A] C) (x : R) :
    b (tensorRight (R := R) (A := A) (algebraMap R B x)) =
      algebraMap A C (algebraMap R A x) := by
  rw [tensorRight_apply,←Algebra.TensorProduct.algebraMap_apply',
    Algebra.TensorProduct.algebraMap_apply]
  exact b.commutes (algebraMap R A x)
end TensorConstants

section AlgebraicConstants
variable {F : Type u} {C : Type v} {P : Type z} {M : Type w}
variable [Field F] [Field C] [Field P] [Field M]
variable [Algebra F C] [Algebra F P] [Algebra F M]
variable [Algebra.IsAlgebraic F C] [IsAlgClosed P]

/-- Algebraic global constants MUST factor through the actual algebraically closed
constant subfield of the local function closure. No arbitrary compatible map is an input. -/
def factorConstants (c : P →ₐ[F] M) (g : C →ₐ[F] M) : C →ₐ[F] P := by
  let hs : ∀ x : C, ((minpoly F x).map (algebraMap F c.fieldRange)).Splits := fun x => by
    have hc : c.equivFieldRange.toRingEquiv.toRingHom.comp (algebraMap F P) =
        algebraMap F c.fieldRange := RingHom.ext fun a => c.equivFieldRange.commutes a
    simpa only [Polynomial.map_map,hc] using
      (IsAlgClosed.splits ((minpoly F x).map (algebraMap F P))).map c.equivFieldRange.toRingHom
  let g' := (IntermediateField.algHomEquivAlgHomOfSplits M c.fieldRange hs).symm g
  exact c.equivFieldRange.symm.toAlgHom.comp g'

@[simp] theorem factorConstants_value (c : P →ₐ[F] M) (g : C →ₐ[F] M) (x : C) :
    c (factorConstants c g x) = g x := by
  let hs : ∀ x : C, ((minpoly F x).map (algebraMap F c.fieldRange)).Splits := fun x => by
    have hc : c.equivFieldRange.toRingEquiv.toRingHom.comp (algebraMap F P) =
        algebraMap F c.fieldRange := RingHom.ext fun a => c.equivFieldRange.commutes a
    simpa only [Polynomial.map_map,hc] using
      (IsAlgClosed.splits ((minpoly F x).map (algebraMap F P))).map c.equivFieldRange.toRingHom
  let g' := (IntermediateField.algHomEquivAlgHomOfSplits M c.fieldRange hs).symm g
  exact congrArg Subtype.val (c.equivFieldRange.apply_symm_apply (g' x))
end AlgebraicConstants

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (S : CoreDescent h27 D) (T : TorsionCoreDescent h27 D S)
variable (J : ∀ w : Index h27 D, LocalCoreBaseChange h27 D w)

/-- The original whole global field square, through the SAME actual core base change. -/
theorem localCoreValue_constants (w : Index h27 D) (x : WholeField D) :
    localCoreValue h27 D S T J w (algebraMap (WholeField D) S.core.A x) =
      functionFieldBase h27 D w (finiteValue D w x) := by
  change coverValue _ _ _
    ((J w).baseChange (tensorRight
      ((T.baseChange (tensorRight (algebraMap (WholeField D) S.core.A x)))))) = _
  rw [tensorScalar,tensorScalar,coverValue_constants]
  rfl

/-- Genuine SAME-core algebraic constants, inside the original local function closure. -/
def globalConstantValue (w : Index h27 D) :
    AlgebraicConstants h27 D S →+* FunctionClosure h27 D w :=
  (localClosureValue h27 D S T J w).comp
    (algebraMap (AlgebraicConstants h27 D S) (Closure h27 D S))

@[simp] theorem globalConstantValue_constants (w : Index h27 D) (x : WholeField D) :
    globalConstantValue h27 D S T J w
      (algebraMap (WholeField D) (AlgebraicConstants h27 D S) x) =
      functionFieldBase h27 D w (finiteValue D w x) := by
  change localClosureValue h27 D S T J w
    (algebraMap (WholeField D) (Closure h27 D S) x) = _
  rw [IsScalarTower.algebraMap_apply (WholeField D) (CoreFunctions h27 D S)
    (Closure h27 D S),localClosureValue_base]
  rw [IsScalarTower.algebraMap_apply (WholeField D) S.core.A (CoreFunctions h27 D S),
    localFunctionValue_coordinates,localCoreValue_constants]

variable (w : Index h27 D) (A : ArithmeticProjection h27 D w)
local notation "p" => ActualNonarchPrimeStrip.prime D w

/-- The scalar map is the ACTUAL original whole-field embedding into the native closure. -/
@[reducible] def nativeModAlgebra : Algebra (WholeField D) (PadicAlgCl p) :=
  (closureValue D w).toAlgebra
/-- Native scalar map into the SAME local function closure, via its actual constants. -/
@[reducible] def functionModAlgebra : Algebra (WholeField D) (FunctionClosure h27 D w) :=
  ((A.constants h27 D w).comp (closureValue D w)).toAlgebra

/-- The already fixed local arithmetic constant inclusion, with its same native base. -/
def nativeConstantEmbedding :
    letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
    letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
    PadicAlgCl p →ₐ[WholeField D] FunctionClosure h27 D w := by
  letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
  letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
  exact { A.constants h27 D w with commutes' := fun _ => rfl }

/-- The actual global-constant image respects the SAME native whole-field embedding. -/
def globalConstantEmbedding :
    letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
    AlgebraicConstants h27 D S →ₐ[WholeField D] FunctionClosure h27 D w := by
  letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
  exact { globalConstantValue h27 D S T J w with
    commutes' := fun x => by
      change globalConstantValue h27 D S T J w
        (algebraMap (WholeField D) (AlgebraicConstants h27 D S) x) =
          A.constants h27 D w (closureValue D w x)
      rw [globalConstantValue_constants]
      exact (A.constants_base h27 D w (finiteValue D w x)).symm }

/-- Forced native localization of ALL global algebraic constants, before any torsion quotient. -/
def constantLocalization :
    letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
    AlgebraicConstants h27 D S →ₐ[WholeField D] PadicAlgCl p := by
  letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
  letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
  exact factorConstants (nativeConstantEmbedding h27 D w A)
    (globalConstantEmbedding h27 D S T J w A)

@[simp] theorem constantLocalization_value (a : AlgebraicConstants h27 D S) :
    A.constants h27 D w (constantLocalization h27 D S T J w A a) =
      globalConstantValue h27 D S T J w a :=
by
  letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
  letI : Algebra (WholeField D) (FunctionClosure h27 D w) := functionModAlgebra h27 D w A
  exact factorConstants_value (nativeConstantEmbedding h27 D w A)
    (globalConstantEmbedding h27 D S T J w A) a

/-- The whole native field mark is unchanged by this derived factorization. -/
@[simp] theorem constantLocalization_whole (x : WholeField D) :
    constantLocalization h27 D S T J w A
      (algebraMap (WholeField D) (AlgebraicConstants h27 D S) x) = closureValue D w x :=
by
  letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
  exact (constantLocalization h27 D S T J w A).commutes x

/-- ALL original constant root choices retain their native field equation. -/
theorem constantLocalization_root (n : ℕ) (a : AlgebraicConstants h27 D S) (x : WholeField D)
    (h : a ^ n = algebraMap (WholeField D) (AlgebraicConstants h27 D S) x) :
    constantLocalization h27 D S T J w A a ^ n = closureValue D w x := by
  rw [←map_pow,h,constantLocalization_whole]

/-- Whole multiplicative field units, BEFORE any roots-of-unity quotient. -/
def unitLocalization : (AlgebraicConstants h27 D S)ˣ →* (PadicAlgCl p)ˣ := by
  letI : Algebra (WholeField D) (PadicAlgCl p) := nativeModAlgebra h27 D w
  exact Units.map (constantLocalization h27 D S T J w A).toRingHom

@[simp] theorem unitLocalization_whole (x : (WholeField D)ˣ) :
    unitLocalization h27 D S T J w A (wholeUnitEmbedding h27 D S x) = nativeUnits D w x := by
  apply Units.ext
  exact constantLocalization_whole h27 D S T J w A (x : WholeField D)

/-- The SAME global Kummer root equation gives actual native perfection membership.
This is not a norm-one assertion and does not extend the partial logarithm domain. -/
theorem unitLocalization_mem_perfected (n : ℕ) (hn : 0 < n)
    (a : (AlgebraicConstants h27 D S)ˣ) (x : (WholeField D)ˣ)
    (h : a ^ n = wholeUnitEmbedding h27 D S x) :
    unitLocalization h27 D S T J w A a ∈ perfectedUnits D w := by
  refine ⟨n,hn,x,?_⟩
  rw [←map_pow,h,unitLocalization_whole]

/-- Global/local arithmetic square on EVERY actual native Galois action, not an added premise. -/
theorem arithmetic_square (G : GlobalArithmeticProjection h27 D S)
    (L : SourceCoreLocalization h27 D S T J w) (g : PiEtale h27 D w)
    (a : AlgebraicConstants h27 D S) :
    constantLocalization h27 D S T J w A (G.val (L.val g) a) =
      galoisAction h27 D w (A.etaleProjection h27 D w g)
        (constantLocalization h27 D S T J w A a) := by
  refine QuotientGroup.induction_on g (fun sigma => ?_)
  apply (A.constants h27 D w).injective
  have hL := DFunLike.congr_fun L.property.2 sigma
  change L.val (curveQuotient h27 D w sigma) =
    rationalToCore h27 D S (rationalRestriction h27 D S T J w sigma) at hL
  have hp : (G.val (L.val (curveQuotient h27 D w sigma)) a : Closure h27 D S) =
      rationalRestriction h27 D S T J w sigma (a : Closure h27 D S) := by
    calc
      _ = (G.val (rationalToCore h27 D S
          (rationalRestriction h27 D S T J w sigma)) a : Closure h27 D S) :=
        congrArg (fun k : CorePi1 h27 D S => (G.val k a : Closure h27 D S)) hL
      _ = _ := projection_rational_value h27 D S G
        (rationalRestriction h27 D S T J w sigma) a
  calc
    A.constants h27 D w (constantLocalization h27 D S T J w A
        (G.val (L.val (curveQuotient h27 D w sigma)) a)) =
        globalConstantValue h27 D S T J w
          (G.val (L.val (curveQuotient h27 D w sigma)) a) :=
      constantLocalization_value h27 D S T J w A _
    _ = localClosureValue h27 D S T J w
        (rationalRestriction h27 D S T J w sigma (a : Closure h27 D S)) :=
      congrArg (localClosureValue h27 D S T J w) hp
    _ = curveAction h27 D w sigma
        (localClosureValue h27 D S T J w (a : Closure h27 D S)) :=
      rationalRestriction_value h27 D S T J w sigma _
    _ = curveAction h27 D w sigma
        (A.constants h27 D w (constantLocalization h27 D S T J w A a)) :=
      congrArg (curveAction h27 D w sigma)
        (constantLocalization_value h27 D S T J w A a).symm
    _ = _ := (A.restriction h27 D w sigma
      (constantLocalization h27 D S T J w A a)).symm

end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationConstants
