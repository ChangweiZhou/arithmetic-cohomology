import RequestProject.Parshin.PrymMultiNode.Lattice
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.PrymKernelTests

/-!
Two commuting ghosts exchange the same pair of root labels but differ on
its internal symmetric-square coordinates. This is an actual representation
and character-frame model, not a construction of the geometric banana roots.
-/

abbrev BananaPair := Bool × Fin 3 → ℚ

def bananaInternalSign (i : Fin 3) : ℚ := if i = 1 then -1 else 1

def bananaFirstGhost : BananaPair →ₗ[ℚ] BananaPair where
  toFun f x := f (!x.1,x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bananaSecondGhost : BananaPair →ₗ[ℚ] BananaPair where
  toFun f x := bananaInternalSign x.2 * f (!x.1,x.2)
  map_add' f g := by funext x; simp [mul_add]
  map_smul' a f := by funext x; simp; ring

theorem bananaFirstGhost_involutive : Function.Involutive bananaFirstGhost := by
  intro f
  funext x
  rcases x with ⟨b,i⟩
  cases b <;> rfl

theorem bananaSecondGhost_involutive : Function.Involutive bananaSecondGhost := by
  intro f
  funext x
  rcases x with ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [bananaSecondGhost,bananaInternalSign]

theorem banana_ghosts_commute :
    bananaFirstGhost.comp bananaSecondGhost = bananaSecondGhost.comp bananaFirstGhost := by
  ext f x
  rfl

theorem banana_ghost_product (f : BananaPair) :
    bananaFirstGhost (bananaSecondGhost f) =
      fun x => bananaInternalSign x.2 * f x := by
  funext x
  rcases x with ⟨b,i⟩
  cases b <;> rfl

def bananaPairCharacterFrame : BananaPair ≃ₗ[ℚ] BananaPair where
  toFun p x := if x.1 then p (false,x.2) - p (true,x.2)
    else p (false,x.2) + p (true,x.2)
  invFun f x := if x.1 then (f (false,x.2)-f (true,x.2))/2
    else (f (false,x.2)+f (true,x.2))/2
  left_inv p := by
    funext x
    rcases x with ⟨b,i⟩
    cases b <;> simp
  right_inv f := by
    funext x
    rcases x with ⟨b,i⟩
    cases b <;> simp <;> ring
  map_add' p q := by
    funext x
    rcases x with ⟨b,i⟩
    cases b <;> simp <;> ring
  map_smul' a p := by
    funext x
    rcases x with ⟨b,i⟩
    cases b <;> simp <;> ring

def bananaFirstNegative (x : Bool × Fin 3) : Bool := x.1

def bananaSecondNegative (x : Bool × Fin 3) : Bool :=
  if x.2 = 1 then !x.1 else x.1

def bananaEigenSign (b : Bool) : ℚ := if b then -1 else 1

theorem banana_character_frame_first (p : BananaPair) :
    bananaFirstGhost (bananaPairCharacterFrame p) =
      bananaPairCharacterFrame (fun x => bananaEigenSign (bananaFirstNegative x) * p x) := by
  funext x
  rcases x with ⟨b,i⟩
  cases b <;> simp [bananaFirstGhost,bananaPairCharacterFrame,bananaEigenSign,bananaFirstNegative]
  all_goals ring

theorem banana_character_frame_second (p : BananaPair) :
    bananaSecondGhost (bananaPairCharacterFrame p) =
      bananaPairCharacterFrame (fun x => bananaEigenSign (bananaSecondNegative x) * p x) := by
  funext x
  rcases x with ⟨b,i⟩
  cases b <;> fin_cases i <;>
    simp [bananaSecondGhost,bananaPairCharacterFrame,bananaEigenSign,
      bananaSecondNegative,bananaInternalSign]
  all_goals ring

def bananaPairCharacter (x : Bool × Fin 3) : PrymMultiNode.TwoCharacter :=
  (bananaFirstNegative x,bananaSecondNegative x)

theorem banana_pair_character_census :
    (Finset.univ.filter (fun x => bananaPairCharacter x = (false,false))).card = 2 ∧
    (Finset.univ.filter (fun x => bananaPairCharacter x = (true,false))).card = 1 ∧
    (Finset.univ.filter (fun x => bananaPairCharacter x = (false,true))).card = 1 ∧
    (Finset.univ.filter (fun x => bananaPairCharacter x = (true,true))).card = 2 := by decide +kernel

abbrev BananaPacketCoordinates := Fin 93 ⊕ (Fin 16 × (Bool × Fin 3))

def bananaPacketCharacter : BananaPacketCoordinates → PrymMultiNode.TwoCharacter :=
  Sum.elim (fun _ => (false,false)) (fun x => bananaPairCharacter x.2)

theorem banana_packet_rank : Fintype.card BananaPacketCoordinates = 189 := by decide +kernel

theorem banana_packet_character_census :
    (Finset.univ.filter (fun x => bananaPacketCharacter x = (false,false))).card = 125 ∧
    (Finset.univ.filter (fun x => bananaPacketCharacter x = (true,false))).card = 16 ∧
    (Finset.univ.filter (fun x => bananaPacketCharacter x = (false,true))).card = 16 ∧
    (Finset.univ.filter (fun x => bananaPacketCharacter x = (true,true))).card = 32 := by decide +kernel

theorem banana_packet_individual_margins :
    PrymMultiNode.firstMargin bananaPacketCharacter = 48 ∧
    PrymMultiNode.secondMargin bananaPacketCharacter = 48 := by decide +kernel

/-- The changed simultaneous representation has the same actual two-node
adjunction determinant. It is classified as an invariant inclusion away
from two; geometric identification is a separate input. -/
theorem banana_framed_adjunction_determinant {A : Type*} [CommRing A] (t₁ t₂ : A) :
    (PrymMultiNode.twoNodeAdjunctionMatrix t₁ t₂ bananaPacketCharacter).det =
      PrymMultiNode.baseCoefficient t₁ t₂ (t₁^24*t₂^24) :=
  PrymMultiNode.genus_three_twoNodeAdjunction_determinant t₁ t₂ _
    banana_packet_individual_margins.1 banana_packet_individual_margins.2

end ArithCoh.Parshin.PrymKernelTests
