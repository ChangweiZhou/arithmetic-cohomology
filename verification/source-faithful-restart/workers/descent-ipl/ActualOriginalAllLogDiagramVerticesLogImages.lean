import ActualOriginalAllLogDiagramVerticesNative
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.IsField

/-!
# The literal predecessor logarithmic field and successor WHOLE-field image

IUT III Proposition3.3(i)-(ii), Remark3.3.1, and Proposition3.7(i), pp99-110.
The finite logarithmic carrier is the ACTUAL prequotient-unit perfection with
its analytic-log field structure. Its finite local field is the inverse image
of the original finite completion, not a new field carrying an integer label.

A chosen full vertical prime-strip log-link has an induced local field
interpretation. That is an EARLIER source output, not furnished by the defining
native logFieldEquiv. The packet output below will remain explicitly conditional
on this same chosen source interpretation; the full strip's category/orbispace
provenance and its source existence are NOT asserted by this component.
No SHE, permitted-output bound, fixed-q membership or approximation input occurs.
-/
noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImages
open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualLocalFieldRealization
open ActualOriginalAllLogDiagramVerticesFields

variable (p : Nat.Primes) (L : NativeLogarithm p)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- A genuine subfield of the unit-perfection logarithmic FIELD. -/
def localLogField : Subfield (LogField L) :=
  K.toSubfield.comap (logFieldEquiv L).toRingHom

/-- Its defining analytic field interpretation lands in the actual finite field. -/
def localLogEquiv : localLogField p L K ≃+* K where
  toFun x := ⟨logFieldEquiv L x,x.property⟩
  invFun x := ⟨(logFieldEquiv L).symm x,by
    change logFieldEquiv L ((logFieldEquiv L).symm x) ∈ K
    simpa only [RingEquiv.apply_symm_apply] using x.property⟩
  left_inv x := Subtype.ext ((logFieldEquiv L).symm_apply_apply x)
  right_inv x := Subtype.ext ((logFieldEquiv L).apply_symm_apply x)
  map_mul' x y := Subtype.ext ((logFieldEquiv L).map_mul x y)
  map_add' x y := Subtype.ext ((logFieldEquiv L).map_add x y)

/-- Qp scalars are transported through the actual analytic field interpretation. -/
instance localLogAlgebra : Algebra ℚ_[p] (localLogField p L K) :=
  ((localLogEquiv p L K).symm.toRingHom.comp (algebraMap ℚ_[p] K)).toAlgebra

def localLogAlgEquiv : localLogField p L K ≃ₐ[ℚ_[p]] K :=
  { localLogEquiv p L K with
    commutes' _ := (localLogEquiv p L K).apply_symm_apply _ }

instance localLogFinite [Module.Finite ℚ_[p] K] :
    Module.Finite ℚ_[p] (localLogField p L K) :=
  Module.Finite.equiv (localLogAlgEquiv p L K).symm.toLinearEquiv

@[simp] theorem localLogEquiv_value (x : localLogField p L K) :
    ((localLogEquiv p L K x : K) : PadicAlgCl p) = logFieldEquiv L x := rfl

/-- This carrier actually is an analytic unit class, with no pointwise log of
an arbitrary nonunit rational function being asserted. -/
theorem localLogField_is_unit_class (x : localLogField p L K) :
    ∃ a : ActualGaloisUnits.UnitsBar p, tautologicalLog L a = (x : LogField L) :=
  tautologicalLog_surjective L x


/-- The entire local log field, not merely its chosen finite ground stage. -/
instance closureLogAlgebra : Algebra ℚ_[p] (LogField L) :=
  ((logFieldEquiv L).symm.toRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))).toAlgebra

def closureLogEquiv : LogField L ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  { logFieldEquiv L with
    commutes' _ := (logFieldEquiv L).apply_symm_apply _ }

section SourceCapsule
open scoped TensorProduct
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualSourceDeterminantWeights ActualInitialThetaWeightedArch
variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)

/-- The arithmetic source/target choices for ONE genuine predecessor capsule.
This is not an all-integer family obtained by relabelling a fixed vertex.
The prime/place correspondences are output data of the chosen original log-link.
Their source existence and full categorical/orbispace provenance are separate. -/
structure PredecessorCapsule where
  predecessor : Labels S.initial j → Vertex h27
  finitePlace : ∀ a, FinitePlace (Field h27 S) ≃
    FinitePlace (Field h27 (predecessor a))
  finite_prime : ∀ a w,
    residueChar (finitePlace a w) = residueChar w
  archPlace : ∀ a, InfinitePlace (Field h27 S) ≃
    InfinitePlace (Field h27 (predecessor a))

variable (C : PredecessorCapsule h27 S j)

local instance successorPrime (prime : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) prime) :
    Fact (residueChar (S.initial.V.sectFin w.val) = prime) :=
  ⟨(Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property⟩

/-- SAME original predecessor valuation-section lift, not an anonymous factor. -/
def predecessorPlace (a : Labels S.initial j) (w : FinitePlace (Field h27 S)) :=
  (C.predecessor a).initial.V.sectFin (C.finitePlace a w)

local instance predecessorPrime (prime : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) prime) :
    Fact (residueChar (predecessorPlace h27 S j C a w.val) = prime) :=
  ⟨(Iut.residueChar_eq_of_liesOver
    ((C.predecessor a).initial.V.sectFin_liesOver (C.finitePlace a w.val))).trans
      ((C.finite_prime a w.val).trans w.property)⟩

abbrev SuccessorGround (prime : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) prime) :=
  completionImage prime (S.initial.V.sectFin w.val)
abbrev PredecessorGround (prime : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) prime) :=
  completionImage prime (predecessorPlace h27 S j C a w.val)

abbrev FiniteLogFactor (prime : Nat.Primes) (a : Labels S.initial j) :=
  LogField ((C.predecessor a).nativeLog prime)

/-- All original tuples remain, and each factor is a genuine unit perfection.
This is the underlying algebraic ring of the source ind-topological packet;
no assertion identifying an unspecified topology with the source is made. -/
abbrev FiniteLogPacket (prime : Nat.Primes) :=
  ∀ _t : FiniteTuple S.initial j prime, ⨂[ℚ_[prime]] a, FiniteLogFactor h27 S j C prime a

abbrev ArchLogFactor (t : ArchTuple S.initial j) (a : Labels S.initial j) :=
  ((C.predecessor a).initial.V.sectInf (C.archPlace a (t a))).Completion

local instance successorArchAlgebra (w : InfinitePlace (Field h27 S)) :
    Algebra ℝ (S.initial.V.sectInf w).Completion := realAlgebra S.initial _
local instance predecessorArchAlgebra (a : Labels S.initial j)
    (w : InfinitePlace (Field h27 S)) :
    Algebra ℝ ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion :=
  realAlgebra (C.predecessor a).initial _

/-- This is the actual archimedean logarithmic universal-cover coordinate;
the genuine exponential/deck relation is retained by archGraph in Partial. -/
abbrev ArchLogPacket :=
  ∀ t : ArchTuple S.initial j, ⨂[ℝ] a, ArchLogFactor h27 S j C t a

abbrev PredecessorTensorRing :=
  (∀ prime : Nat.Primes, FiniteLogPacket h27 S j C prime) × ArchLogPacket h27 S j C

/-- EXACT FIELD-INTERPRETATION COMPONENT of the earlier III3.3/3.4 input.
It retains ALL places and labels of the same predecessor capsule. A full
F-prime-strip log-link must supply this jointly with its raw-unit/own-mu
Kummer and category/orbispace data. This record alone neither supplies nor
claims that missing provenance/existence, and is not called the full link.
There are no region, bound, q membership or simultaneous-intertwining fields. -/
structure FieldInterpretation where
  finiteInterpretation : ∀ (prime : Nat.Primes) (a : Labels S.initial j)
    (_w : BaseFiber (F := Field h27 S) prime),
    PadicAlgCl prime ≃ₐ[ℚ_[prime]] FiniteLogFactor h27 S j C prime a
  finiteGalois : ∀ (prime : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) prime),
    ActualGaloisUnits.GK prime (SuccessorGround h27 S prime w) ≃ₜ*
      ActualGaloisUnits.GK prime (PredecessorGround h27 S j C prime a w)
  finite_equivariant : ∀ (prime : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) prime)
    (sigma : ActualGaloisUnits.GK prime (SuccessorGround h27 S prime w))
    (x : PadicAlgCl prime),
    finiteInterpretation prime a w (sigma x) =
      logarithmicGalois ((C.predecessor a).nativeLog prime)
        (finiteGalois prime a w sigma) (finiteInterpretation prime a w x)
  archInterpretation : ∀ (a : Labels S.initial j) (w : InfinitePlace (Field h27 S)),
    (S.initial.V.sectInf w).Completion ≃ₐ[ℝ]
      ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion

variable (I : FieldInterpretation h27 S j C)

local instance successorPadicAlgebra (prime : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) prime) :
    Algebra ℚ_[prime] (Iut.completionAt S.initial.Kt (S.initial.V.sectFin w.val)) :=
  padicAlgebra (successorPrime h27 S prime w).out

/-- Genuine successor localization followed by the SAME chosen local log-link
field interpretation. In particular, this is not native same-vertex logValue. -/
def finiteWholeValue (prime : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) prime) :
    Field h27 S →+* FiniteLogFactor h27 S j C prime a :=
  (I.finiteInterpretation prime a w).toRingHom.comp
    ((completionEmbedding prime (S.initial.V.sectFin w.val)).toRingHom.comp
      (finiteValue S.initial w.val))

def archWholeValue (a : Labels S.initial j) (w : InfinitePlace (Field h27 S)) :
    Field h27 S →+* ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion :=
  (I.archInterpretation a w).toRingHom.comp (archValue S.initial w)

/-- The WHOLE successor field enters EVERY tensor summand through label alpha. -/
def finiteImage (a : Labels S.initial j) (prime : Nat.Primes) :
    Field h27 S →+* FiniteLogPacket h27 S j C prime :=
  RingHom.pi (fun t =>
    (PiTensorProduct.singleAlgHom (R := ℚ_[prime])
      (A := FiniteLogFactor h27 S j C prime) a).toRingHom.comp
        (finiteWholeValue h27 S j C I prime a (t a)))

def archImage (a : Labels S.initial j) :
    Field h27 S →+* ArchLogPacket h27 S j C :=
  RingHom.pi (fun t =>
    (PiTensorProduct.singleAlgHom (R := ℝ)
      (A := ArchLogFactor h27 S j C t) a).toRingHom.comp
        (archWholeValue h27 S j C I a (t a)))

def wholeImage (a : Labels S.initial j) :
    Field h27 S →+* PredecessorTensorRing h27 S j C :=
  (RingHom.pi (fun prime => finiteImage h27 S j C I a prime)).prod
    (archImage h27 S j C I a)

/-- A true character of the actual arch tensor, used only to prove injectivity. -/
def archCharacter (t : ArchTuple S.initial j) :
    (⨂[ℝ] a, ArchLogFactor h27 S j C t a) →ₐ[ℝ] ℂ :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℝ (Labels S.initial j) ℂ).compLinearMap
      (fun a => (chartReal (C.predecessor a).initial _).toLinearMap))
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

@[simp] theorem archCharacter_single (t : ArchTuple S.initial j)
    (a : Labels S.initial j) (x : ArchLogFactor h27 S j C t a) :
    archCharacter h27 S j C t (PiTensorProduct.singleAlgHom (R := ℝ) a x) =
      chartReal (C.predecessor a).initial _ x := by
  simp only [archCharacter, PiTensorProduct.singleAlgHom, MonoidHom.mulSingle_apply,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, AlgEquiv.toLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.mulSingle_eq_of_ne hb]
  · simp

/-- One actual arch summand detects the entire original successor field. -/
theorem wholeImage_injective (a : Labels S.initial j) :
    Function.Injective (wholeImage h27 S j C I a) := by
  intro x y h
  let w : InfinitePlace (Field h27 S) := Classical.choice inferInstance
  let t : ArchTuple S.initial j := fun _ => w
  apply (archWholeValue h27 S j C I a w).injective
  apply (chartReal (C.predecessor a).initial _).injective
  have he := congrArg (fun z : PredecessorTensorRing h27 S j C =>
    archCharacter h27 S j C t (z.2 t)) h
  change archCharacter h27 S j C t
      (PiTensorProduct.singleAlgHom (R := ℝ) a
        (archWholeValue h27 S j C I a (t a) x)) =
    archCharacter h27 S j C t
      (PiTensorProduct.singleAlgHom (R := ℝ) a
        (archWholeValue h27 S j C I a (t a) y)) at he
  simpa only [archCharacter_single] using he

/-- III3.7's MOD field is this literal image subring of the tensor ring. -/
def ImageField (a : Labels S.initial j) := (wholeImage h27 S j C I a).range

/-- The source-to-image field map is forced by the localization, not chosen. -/
def imageEquiv (a : Labels S.initial j) :
    Field h27 S ≃+* ImageField h27 S j C I a :=
  RingEquiv.ofBijective (wholeImage h27 S j C I a).rangeRestrict
    ⟨fun _ _ h => wholeImage_injective h27 S j C I a (congrArg Subtype.val h),
      (wholeImage h27 S j C I a).rangeRestrict_surjective⟩

instance imageFieldStructure (a : Labels S.initial j) : _root_.Field (ImageField h27 S j C I a) :=
  (MulEquiv.isField (Semifield.toIsField (Field h27 S))
    (imageEquiv h27 S j C I a).symm.toMulEquiv).toField

instance imageNumberField (a : Labels S.initial j) :
    NumberField (ImageField h27 S j C I a) :=
  NumberField.of_ringEquiv (Field h27 S) (ImageField h27 S j C I a)
    (imageEquiv h27 S j C I a)

@[simp] theorem imageEquiv_value (a : Labels S.initial j) (x : Field h27 S) :
    ((imageEquiv h27 S j C I a x : ImageField h27 S j C I a) :
      PredecessorTensorRing h27 S j C) = wholeImage h27 S j C I a x := rfl

/-- Exact WHOLE rational-function monoid transport underlying III3.7(i). -/
def imageUnits (a : Labels S.initial j) :
    (Field h27 S)ˣ ≃* (ImageField h27 S j C I a)ˣ :=
  Units.mapEquiv (imageEquiv h27 S j C I a).toMulEquiv

/-- Actual arithmetic categories on the literal MOD image, not on a renamed copy. -/
abbrev ImageArithmetic (a : Labels S.initial j) :=
  ActualOriginalAllLogDiagramVerticesArithmetic.Arithmetic (ImageField h27 S j C I a)
abbrev ImageRealified (a : Labels S.initial j) :=
  Iut.Frobenioid.GlobalRealified (ImageField h27 S j C I a)

end SourceCapsule
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLogImages
