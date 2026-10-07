import RequestProject.Parshin.PrymMultiNode.Census
import RequestProject.Parshin.PrymMultiNode.Lattice

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymMultiNode

/-!
An explicit character-framed model with the two-independent-cycle census.
The census identifies its multiplicities numerically. This is not a producer
of a character basis for the geometric Hodge packet.
-/

def independentTwoMultiplicity (χ : TwoCharacter) : ℕ :=
  if χ.1 then (if χ.2 then 12 else 36) else (if χ.2 then 36 else 105)

def twoCharacterVector (χ : TwoCharacter) : Vector 2 :=
  ![if χ.1 then 1 else 0, if χ.2 then 1 else 0]

theorem independent_two_multiplicity_eq_trace (χ : TwoCharacter) :
    (independentTwoMultiplicity χ : ℤ) =
      characterTraceMultiplicity independentTwo (twoCharacterVector χ) := by
  rw [independent_two_character_trace]
  rcases χ with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

abbrev IndependentTwoCoordinates := CharacterMultiplicityIndex independentTwoMultiplicity

def independentTwoCoordinateCharacter (j : IndependentTwoCoordinates) : TwoCharacter := j.1

theorem independent_two_coordinate_rank : Fintype.card IndependentTwoCoordinates = 189 :=
  by decide +kernel

theorem independent_two_coordinate_margins :
    firstMargin independentTwoCoordinateCharacter = 48 ∧
      secondMargin independentTwoCoordinateCharacter = 48 := by decide +kernel

/-- Actual determinant of the classified two-node invariant inclusion in
this explicit character frame. No determinant-order hypothesis is used. -/
theorem independent_two_framed_adjunction_determinant
    {A : Type*} [CommRing A] (t₁ t₂ : A) :
    (twoNodeAdjunctionMatrix t₁ t₂ independentTwoCoordinateCharacter).det =
      baseCoefficient t₁ t₂ (t₁^24 * t₂^24) :=
  genus_three_twoNodeAdjunction_determinant t₁ t₂ _
    independent_two_coordinate_margins.1 independent_two_coordinate_margins.2

end ArithCoh.Parshin.PrymMultiNode
