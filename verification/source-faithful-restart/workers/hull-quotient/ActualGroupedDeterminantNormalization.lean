import ActualSourceDeterminantWeights
import ActualSelectedFactorStructure
import Iut.Concrete.LocalConstruct.ThetaAdmissible

/-!
# Common weighted determinant exponent on genuine source place tuples

III Remark3.1.1(ii)-(iv), pp94-97; Remark3.9.5(vii)(Ob3), pp131-133.
The selected label is written none, with the remaining actual capsule labels
some alpha. This is a reindexing of the actual source place product. Its
weights are the already constructed completion-extension degree products.
No region or hull is replaced here: this file proves the dimension/exponent
normalization needed when the ORIGINAL hull determinants are assembled.

For a fixed rational prime, d0 times the sum of the weighted selected-field
ranks is N_E times (sum of actual Fmod completion degrees)^(card tail labels).
The same integer is independent of the chosen0place. Identifying that actual
completion-degree sum with [Fmod:Q], and taking a common sufficiently divisible
integer across rational primes/stack twists, are separate arithmetic steps.
The normalized-log-volume denominator from III3.1.1(ii) is not inserted into M.
-/

noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualGroupedDeterminantNormalization

open NumberField Module Iut.LocalConstruct
open Iut.SourceFaithful.ActualCompletionTower
open Iut.SourceFaithful.ActualSourceDeterminantWeights
open Iut.SourceFaithful.ActualSelectedFactorStructure

variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]
variable (p : Nat.Primes)
variable {A : Type} [Fintype A] [DecidableEq A]
variable (chosen : Option A → BaseFiber (F := F) p → FinitePlace L)
variable [liesOver : ∀ α w, Fact (FinitePlace.LiesOver (chosen α w) w.val)]

local instance basePadic (w : BaseFiber (F := F) p) : Algebra ℚ_[p] (completionAt F w.val) :=
  padicAlgebra w.property
local instance chosenPadic (α : Option A) (w : BaseFiber (F := F) p) :
    Algebra ℚ_[p] (completionAt L (chosen α w)) :=
  padicAlgebra (chosen_residueChar p chosen α w)

/-- Actual base completion degree, not the unrelated defined number e*f. -/
def baseRank (w : BaseFiber (F := F) p) : ℕ :=
  Module.finrank ℚ_[p] (completionAt F w.val)

theorem baseRank_pos (w : BaseFiber (F := F) p) : 0 < baseRank p w := by
  haveI := finite_padicAlgebra w.property
  exact Module.finrank_pos

/-- Actual upstairs completion degree with its original Qp scalar structure. -/
def chosenRank (α : Option A) (w : BaseFiber (F := F) p) : ℕ :=
  Module.finrank ℚ_[p] (completionAt L (chosen α w))

/-- The actual source tuple with the selected0place held fixed. -/
def markedTuple (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) : PacketIndex (A := Option A) (F := F) p :=
  fun α => α.elim w0 tail

/-- The actual tensor-packet place family, including every source branch. -/
def markedPlaces (w0 : BaseFiber (F := F) p) (tail : A → BaseFiber (F := F) p) :
    Option A → Place L := packetPlaces p chosen (markedTuple p w0 tail)

theorem markedPlaces_over (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) (α : Option A) :
    IsOver L p (markedPlaces p chosen w0 tail α) :=
  (isOver_finite_iff p _).2 (chosen_residueChar p chosen α _)

local instance markedSelectedOver (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) :
    Fact (IsOver L p (markedPlaces p chosen w0 tail none)) :=
  ⟨markedPlaces_over p chosen w0 tail none⟩

local instance markedSelectedAlgebra (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) :
    Algebra (SelectedField (markedPlaces p chosen w0 tail) none)
      (Packet p (markedPlaces p chosen w0 tail)) :=
  selectedAlgebra p (markedPlaces p chosen w0 tail) none

/-- Actual selected-field rank of the source tensor summand. -/
def nativeRank (w0 : BaseFiber (F := F) p) (tail : A → BaseFiber (F := F) p) : ℕ :=
  Module.finrank (SelectedField (markedPlaces p chosen w0 tail) none)
    (Packet p (markedPlaces p chosen w0 tail))

theorem chosenRank_tower (v : PacketIndex (A := Option A) (F := F) p) (α : Option A) :
    chosenRank p chosen α (v α) = baseRank p (v α) * sourceDegree p chosen v α := by
  letI : Fact (residueChar (v α).val = p) := ⟨(v α).property⟩
  letI : Fact (residueChar (chosen α (v α)) = p) :=
    ⟨chosen_residueChar p chosen α (v α)⟩
  letI : Fact (FinitePlace.LiesOver (chosen α (v α)) (v α).val) := liesOver α (v α)
  exact localDegree_tower p (v α).val (chosen α (v α))

set_option backward.isDefEq.respectTransparency false in
/-- Dimension of the genuine Qp tensor product, computed from its actual factors. -/
theorem packetRank_product (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) :
    Module.finrank ℚ_[p] (Packet p (markedPlaces p chosen w0 tail)) =
      ∏ α, chosenRank p chosen α (markedTuple p w0 tail α) := by
  classical
  letI : DecidableEq (Option A) := fun a b => Classical.propDecidable (a = b)
  change Module.finrank (baseField (.finite p))
    (Tensor L (.finite p) (markedPlaces p chosen w0 tail)) = _
  rw [finrank_tensor_eq_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  apply Finset.prod_congr rfl
  intro α _
  letI : Algebra ℚ_[p] (completionAt L (finPart L (markedPlaces p chosen w0 tail α))) :=
    padicAlgebra (markedPlaces_over p chosen w0 tail α).residueChar_finPart
  exact (completionAlgEquivFactor p (markedPlaces p chosen w0 tail α)
    (markedPlaces_over p chosen w0 tail α)).toLinearEquiv.finrank_eq.symm

/-- The selected-field dimension is tied to the same genuine Qp tensor rank. -/
theorem nativeRank_tower (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) :
    chosenRank p chosen none w0 * nativeRank p chosen w0 tail =
      Module.finrank ℚ_[p] (Packet p (markedPlaces p chosen w0 tail)) := by
  let c := markedPlaces p chosen w0 tail
  letI : Algebra ℚ_[p] (SelectedField c none) := selectedPadicAlgebra p c none
  letI := selectedScalarTower p c none
  letI := finite_padicAlgebra (markedPlaces_over p chosen w0 tail none).residueChar_finPart
  letI := selected_finite p c none
  exact Module.finrank_mul_finrank ℚ_[p] (SelectedField c none) (Packet p c)

/-- Product of actual upstairs degrees factors by the exact source N_v. -/
theorem tupleDegree_factor (v : PacketIndex (A := Option A) (F := F) p) :
    (∏ α, chosenRank p chosen α (v α)) =
      sourceNv p chosen v * ∏ α, baseRank p (v α) := by
  unfold sourceNv
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro α _
  rw [chosenRank_tower, Nat.mul_comm]

/-- Exact native local exponent of the grouped weighted hull determinant. -/
def nativeExponent (w0 : BaseFiber (F := F) p) : ℕ :=
  ∑ tail : A → BaseFiber (F := F) p,
    sourceWeight p chosen (markedTuple p w0 tail) * nativeRank p chosen w0 tail

/-- Keep the actual completion-degree sum as the source normalization prescribes. -/
def baseDegreeSum : ℕ := ∑ w : BaseFiber (F := F) p, baseRank p w

/-- The common integer BEFORE any degree-to-log-volume normalization. -/
def commonExponent : ℕ :=
  sourceDenominator p chosen * baseDegreeSum (F := F) p ^ Fintype.card A

/-- Per-summand cancellation: the selected completion degree is not discarded. -/
theorem weightedRank_cancel (w0 : BaseFiber (F := F) p)
    (tail : A → BaseFiber (F := F) p) :
    sourceDegree p chosen (markedTuple p w0 tail) none *
        (sourceWeight p chosen (markedTuple p w0 tail) * nativeRank p chosen w0 tail) =
      sourceDenominator p chosen * ∏ α, baseRank p (tail α) := by
  have ht := nativeRank_tower p chosen w0 tail
  rw [packetRank_product, tupleDegree_factor, Fintype.prod_option] at ht
  have hd := chosenRank_tower p chosen (markedTuple p w0 tail) none
  have hw := sourceWeight_clears p chosen (markedTuple p w0 tail)
  have hf := baseRank_pos p w0
  simp only [markedTuple, Option.elim_none, Option.elim_some] at ht hd
  rw [hd] at ht
  apply Nat.eq_of_mul_eq_mul_left hf
  calc
    _ = sourceWeight p chosen (markedTuple p w0 tail) *
        ((baseRank p w0 * sourceDegree p chosen (markedTuple p w0 tail) none) *
          nativeRank p chosen w0 tail) := by ring
    _ = sourceWeight p chosen (markedTuple p w0 tail) *
        (sourceNv p chosen (markedTuple p w0 tail) *
          (baseRank p w0 * ∏ α, baseRank p (tail α))) := by rw [ht]
    _ = _ := by rw [← mul_assoc, Nat.mul_comm _ (sourceNv p chosen _), hw]; ring

/-- ONE global integer at this rational prime, independent of the selected0place. -/
theorem nativeExponent_common (w0 : BaseFiber (F := F) p) :
    sourceDegree p chosen (markedTuple p w0 (fun _ => w0)) none *
      nativeExponent p chosen w0 = commonExponent p chosen := by
  unfold nativeExponent commonExponent
  rw [Finset.mul_sum]
  calc
    _ = ∑ tail : A → BaseFiber (F := F) p,
        sourceDenominator p chosen * ∏ α, baseRank p (tail α) := by
      apply Finset.sum_congr rfl
      intro tail _
      exact weightedRank_cancel p chosen w0 tail
    _ = sourceDenominator p chosen *
        (∑ tail : A → BaseFiber (F := F) p, ∏ α, baseRank p (tail α)) :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by
      have hsum : (∑ tail : A → BaseFiber (F := F) p, ∏ α, baseRank p (tail α)) =
          ∏ _α : A, ∑ w : BaseFiber (F := F) p, baseRank p w :=
        by
          have hi : @Finset.univ (A → BaseFiber (F := F) p)
                (packetIndex_fintype (A := A) (F := F) p) =
              @Finset.univ (A → BaseFiber (F := F) p) Pi.instFintype := by
            ext x
            simp only [Finset.mem_univ]
          rw [hi]
          exact (Fintype.prod_sum
            (fun (_α : A) (w : BaseFiber (F := F) p) => baseRank p w)).symm
      rw [hsum]
      simp only [baseDegreeSum, Finset.prod_const, Finset.card_univ]

/-- A marked source0place supplies positivity of the genuine completion-degree sum. -/
theorem baseDegreeSum_pos (w0 : BaseFiber (F := F) p) :
    0 < baseDegreeSum (F := F) p := by
  have hle : baseRank p w0 ≤ baseDegreeSum (F := F) p :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w0)
  exact (baseRank_pos p w0).trans_le hle

/-- The common exponent is a positive integer, as required by Ob3-2. -/
theorem commonExponent_pos (w0 : BaseFiber (F := F) p) :
    0 < commonExponent p chosen :=
  Nat.mul_pos (sourceDenominator_pos p chosen) (pow_pos (baseDegreeSum_pos p w0) _)

/-- Local normalization divides the common integer exactly; no fractional tensor power. -/
theorem selectedDegree_dvd_common (w0 : BaseFiber (F := F) p) :
    sourceDegree p chosen (markedTuple p w0 (fun _ => w0)) none ∣ commonExponent p chosen := by
  rw [← nativeExponent_common p chosen w0]
  exact dvd_mul_right _ _

end Iut.SourceFaithful.ActualGroupedDeterminantNormalization

/- Scoped axiom audit of this module only, run with its cache export. -/
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.basePadic
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.chosenPadic
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.baseRank
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.baseRank_pos
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.chosenRank
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.markedTuple
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.markedPlaces
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.markedPlaces_over
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.markedSelectedOver
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.markedSelectedAlgebra
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.nativeRank
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.chosenRank_tower
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.packetRank_product
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.nativeRank_tower
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.tupleDegree_factor
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.nativeExponent
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.baseDegreeSum
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.commonExponent
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.weightedRank_cancel
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.nativeExponent_common
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.baseDegreeSum_pos
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.commonExponent_pos
#print axioms Iut.SourceFaithful.ActualGroupedDeterminantNormalization.selectedDegree_dvd_common
