import ActualOriginalAllLogDiagramVerticesLogImages

/-!
# Original selected places and common-prime field factors agree literally

The all-place tensor uses a common rational prime p. The original PiX/unit
system uses the prime defined from its selected native place. These are
proved to be the SAME prime, and the actual finite ground fields agree by
dependent reindexing along that equality, with the original completion map.
There is no new scalar structure, field isomorphism or replacement completion.
UNVERIFIED draft; no compiler process has run for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyPlaceIdentification

open NumberField
open ActualSourceDeterminantWeights
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j)

/-- Literal equality, derived from the original selected-place lies-over
relation and this capsule's original prime correspondence. -/
theorem predecessor_native_prime (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) :
    ActualNonarchPrimeStrip.prime (C.predecessor a).initial (C.finitePlace a w.val) = p := by
  apply Subtype.ext
  exact (Iut.residueChar_eq_of_liesOver
    ((C.predecessor a).initial.V.sectFin_liesOver (C.finitePlace a w.val))).trans
      ((C.finite_prime a w.val).trans w.property)

theorem successor_native_prime (p : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) p) :
    ActualNonarchPrimeStrip.prime S.initial w.val = p := by
  apply Subtype.ext
  exact (Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property

/-- Equality transport only: both scalar and ambient field retain the SAME
original PadicAlgCl at the proved-equal prime. -/
def reindexGround {p q : Nat.Primes} (h : p = q)
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    IntermediateField ℚ_[q] (PadicAlgCl q) := h ▸ K

/-- Equality transport for the SAME completion image, before specializing to
a p-indexed source place fibre. Fact proofs agree by proof irrelevance. -/
theorem completionImage_reindex {F : Type u} [Field F] [NumberField F]
    (v : FinitePlace F) {p q : Nat.Primes} (h : p = q)
    [Fact (residueChar v = p)] [Fact (residueChar v = q)] :
    reindexGround h (ActualLocalFieldRealization.completionImage p v) =
      ActualLocalFieldRealization.completionImage q v := by
  cases h
  rfl

local instance successorPrime (p : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) p) :
    Fact (residueChar (S.initial.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (S.initial.V.sectFin_liesOver w.val)).trans w.property⟩

local instance predecessorPrime (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) :
    Fact (residueChar (predecessorPlace h27 S j C a w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver
      ((C.predecessor a).initial.V.sectFin_liesOver (C.finitePlace a w.val))).trans
    ((C.finite_prime a w.val).trans w.property)⟩

/-- The native local-field object of the actual predecessor holomorphic
strip is the tensor capsule's original completion-image field. -/
theorem predecessor_ground_eq (p : Nat.Primes) (a : Labels S.initial j)
    (w : BaseFiber (F := Field h27 S) p) :
    reindexGround (predecessor_native_prime h27 S j C p a w)
      (ActualNonarchPrimeStrip.localField (C.predecessor a).initial
        (C.finitePlace a w.val)) = PredecessorGround h27 S j C p a w := by
  letI : Fact (residueChar (predecessorPlace h27 S j C a w.val) =
      (ActualNonarchPrimeStrip.prime (C.predecessor a).initial
        (C.finitePlace a w.val) : ℕ)) := ⟨rfl⟩
  exact completionImage_reindex (predecessorPlace h27 S j C a w.val)
    (predecessor_native_prime h27 S j C p a w)

/-- Same identification for the original successor field, with no independent
choice of completion embedding or Qp algebra structure. -/
theorem successor_ground_eq (p : Nat.Primes)
    (w : BaseFiber (F := Field h27 S) p) :
    reindexGround (successor_native_prime h27 S p w)
      (ActualNonarchPrimeStrip.localField S.initial w.val) =
        SuccessorGround h27 S p w := by
  exact completionImage_reindex (S.initial.V.sectFin w.val)
    (successor_native_prime h27 S p w)

end Iut.SourceFaithful.LocalSourceAssemblyPlaceIdentification

#print axioms Iut.SourceFaithful.LocalSourceAssemblyPlaceIdentification.predecessor_native_prime
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPlaceIdentification.predecessor_ground_eq
#print axioms Iut.SourceFaithful.LocalSourceAssemblyPlaceIdentification.successor_ground_eq
