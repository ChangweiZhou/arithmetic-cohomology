import ActualSourceInd2TensorAction
import ActualSourceDeterminantWeights

/-!
# Source independent isometries on the WHOLE arithmetic place product

III Theorem3.11(Ind2), p154: an independent Ism acts on each direct summand
of each label factor. A source isometry is therefore chosen by (label,place),
NOT independently anew in every tensor tuple. The source place product and
its chosen completion extensions are the exact ones of III Remark3.1.1(iii).
This file assembles precisely those same actions and integral structures.
It does not construct the original Theta/Ind1/Ind3 output family.
-/

noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualSourceInd2Family

open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualSourceInd2TensorAction
open ActualSourceDeterminantWeights

variable {F : Type u} [Field F] [NumberField F]
variable {K : Type v} [Field K] [NumberField K] [Algebra F K]
variable (p : Nat.Primes) (nativeLog : NativeLogarithm p)
variable {A : Type} [Fintype A]
variable (chosen : A → BaseFiber (F := F) p → FinitePlace K)
variable [liesOver : ∀ a w, Fact (FinitePlace.LiesOver (chosen a w) w.val)]

local instance chosenOver (a : A) (w : BaseFiber (F := F) p) :
    Fact (IsOver K p (Place.finite (chosen a w))) :=
  ⟨(isOver_finite_iff p _).mpr (chosen_residueChar p chosen a w)⟩

local instance tupleOver (t : PacketIndex (A := A) (F := F) p) (a : A) :
    Fact (IsOver K p (packetPlaces p chosen t a)) := chosenOver p chosen a (t a)

/-- Exactly one actual Ism choice for each source label and place summand. -/
abbrev SourceIsm := ∀ a w, FactorIsm p nativeLog (Place.finite (chosen a w))

/-- The genuine direct-summand tensor packet of III3.1.1, written as a finite Pi. -/
abbrev SourcePacket := ∀ t : PacketIndex (A := A) (F := F) p,
  Tensor K (.finite p) (packetPlaces p chosen t)

/-- Use the SAME source choice whenever a label/place appears in a tensor tuple. -/
def sourceAction (e : SourceIsm p nativeLog chosen) :
    SourcePacket p chosen ≃ₗ[ℚ_[p]] SourcePacket p chosen :=
  LinearEquiv.piCongrRight fun t => tensorAction p nativeLog (packetPlaces p chosen t)
    (fun a => e a (t a))

/-- Genuine product of the native-log tensor structures, not a containing IV region. -/
def sourceShell : Set (SourcePacket p chosen) :=
  {x | ∀ t, x t ∈ sourceTensorShell p nativeLog (packetPlaces p chosen t)}

/-- Full independently chosen source isometries preserve the actual whole source shell. -/
theorem sourceAction_shell (e : SourceIsm p nativeLog chosen) :
    sourceAction p nativeLog chosen e '' sourceShell p nativeLog chosen ⊆
      sourceShell p nativeLog chosen := by
  rintro _ ⟨x, hx, rfl⟩ t
  exact tensorAction_shell p nativeLog (packetPlaces p chosen t) (fun a => e a (t a))
    ⟨x t, hx t, rfl⟩

/-- In a common summand, the action is literally the original independent tensor action. -/
theorem sourceAction_apply (e : SourceIsm p nativeLog chosen) (x : SourcePacket p chosen)
    (t : PacketIndex (A := A) (F := F) p) :
    sourceAction p nativeLog chosen e x t =
      tensorAction p nativeLog (packetPlaces p chosen t) (fun a => e a (t a)) (x t) := rfl

end Iut.SourceFaithful.ActualSourceInd2Family

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.chosenOver
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.tupleOver
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.SourceIsm
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.SourcePacket
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.sourceAction
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.sourceShell
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.sourceAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd2Family.sourceAction_apply
