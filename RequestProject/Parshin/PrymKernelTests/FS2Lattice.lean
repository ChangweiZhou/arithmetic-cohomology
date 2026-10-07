import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.PrymKernelTests

/-!
The four-edge, two-vertex cover graph has cycles a+b+c+d=0.
Deck-invariant cycles and their actual quotient are constructed over Z.
The integral anti-cycle sublattice differs from that quotient by index two.
The graph's geometric Prym interpretation is external to this module.
-/

def fs2Boundary : (Fin 4 → ℤ) →ₗ[ℤ] ℤ where
  toFun x := x 0+x 1+x 2+x 3
  map_add' x y := by simp; ring
  map_smul' a x := by simp; ring

abbrev FS2Cycles := LinearMap.ker fs2Boundary

def fs2CycleCoordinates : (Fin 3 → ℤ) ≃ₗ[ℤ] FS2Cycles where
  toFun a := ⟨![a 0,a 1,a 2,-(a 0+a 1+a 2)],by
    rw [LinearMap.mem_ker]; simp [fs2Boundary]; ring⟩
  invFun x := ![x.val 0,x.val 1,x.val 2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext
    have h : x.val 0+x.val 1+x.val 2+x.val 3=0 := x.property
    funext i; fin_cases i <;> simp
    linarith
  map_add' a b := by
    apply Subtype.ext
    funext i; fin_cases i <;> simp; all_goals ring
  map_smul' c a := by
    apply Subtype.ext
    funext i; fin_cases i <;> simp; all_goals ring

/-- Deck action transported to the actual cycle coordinates. -/
def fs2Deck : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun a := ![a 1,a 0,-(a 0+a 1+a 2)]
  map_add' a b := by funext i; fin_cases i <;> simp; all_goals ring
  map_smul' c a := by funext i; fin_cases i <;> simp; all_goals ring

theorem fs2Deck_involutive : Function.Involutive fs2Deck := by
  intro a
  funext i; fin_cases i <;> simp [fs2Deck]
  ring

/-- The coordinate action is the literal swap of the two lifted edges
over each of the two base edges. -/
theorem fs2Deck_cycle_coordinates (a : Fin 3 → ℤ) :
    (fs2CycleCoordinates (fs2Deck a)).val =
      ![(fs2CycleCoordinates a).val 1,(fs2CycleCoordinates a).val 0,
        (fs2CycleCoordinates a).val 3,(fs2CycleCoordinates a).val 2] := by
  funext i; fin_cases i <;> simp [fs2CycleCoordinates,fs2Deck]
  ring

abbrev FS2InvariantCycles := LinearMap.ker (fs2Deck-LinearMap.id)

def fs2CharacterProjection : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun a := ![-a 1-a 2,a 0+a 1+2*a 2]
  map_add' a b := by funext i; fin_cases i <;> simp; all_goals ring
  map_smul' c a := by funext i; fin_cases i <;> simp; all_goals ring

theorem fs2_character_projection_surjective : Function.Surjective fs2CharacterProjection := by
  intro y
  refine ⟨![y 0+y 1,-y 0,0],?_⟩
  funext i; fin_cases i <;> simp [fs2CharacterProjection]

/-- Quotienting by all deck-invariant cycles, not merely selecting a
rational anti-eigenspace. -/
theorem fs2_projection_kernel : LinearMap.ker fs2CharacterProjection=FS2InvariantCycles := by
  ext a
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change -a 1-a 2=0 at h0
    change a 0+a 1+2*a 2=0 at h1
    change fs2Deck a-a=0
    funext i; fin_cases i <;> simp [fs2Deck]
    all_goals linarith
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    change a 1-a 0=0 at h0
    change -(a 0+a 1+a 2)-a 2=0 at h2
    change fs2CharacterProjection a=0
    funext i; fin_cases i <;> simp [fs2CharacterProjection]
    all_goals linarith

def fs2CharacterQuotientCoordinates :
    ((Fin 3 → ℤ) ⧸ FS2InvariantCycles) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ fs2_projection_kernel.symm).trans
    (fs2CharacterProjection.quotKerEquivOfSurjective fs2_character_projection_surjective)

/-- Both lifted copies contribute the same node smoothing; their difference
is the actual monodromy coedge on the character quotient. -/
def fs2Coedges : Matrix (Fin 2) (Fin 2) ℤ := !![2,1;0,1]

def fs2DifferenceCoefficients (a : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![a 0-a 1,a 0+a 1+2*a 2]

theorem fs2_coedges_factor_through_actual_quotient (a : Fin 3 → ℤ) :
    fs2Coedges.mulVec (fs2CharacterProjection a)=fs2DifferenceCoefficients a := by
  funext i; fin_cases i <;> simp [fs2Coedges,fs2CharacterProjection,
    fs2DifferenceCoefficients,Matrix.mulVec]
  all_goals ring

theorem fs2_coedge_determinant : fs2Coedges.det=2 := by
  norm_num [fs2Coedges,Matrix.det_fin_two]

def fs2AntiInclusion : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun a := ![a 0,-a 0,a 1]
  map_add' a b := by funext i; fin_cases i <;> simp [add_comm]
  map_smul' c a := by funext i; fin_cases i <;> simp

abbrev FS2AntiCycles := LinearMap.ker (fs2Deck+LinearMap.id)

/-- This inclusion parametrizes the entire integral anti-eigenspace. -/
theorem fs2_anti_cycle_range : LinearMap.range fs2AntiInclusion=FS2AntiCycles := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    change fs2Deck (fs2AntiInclusion b)+fs2AntiInclusion b=0
    funext i; fin_cases i <;> simp [fs2Deck,fs2AntiInclusion]
  · intro h
    have h0 := congrFun h 0
    change a 1+a 0=0 at h0
    refine ⟨![a 0,a 2],?_⟩
    funext i; fin_cases i <;> simp [fs2AntiInclusion]
    linarith

def fs2AntiCharacterMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1,-1;0,2]

theorem fs2_anti_character_inclusion (a : Fin 2 → ℤ) :
    fs2CharacterProjection (fs2AntiInclusion a)=fs2AntiCharacterMatrix.mulVec a := by
  funext i; fin_cases i <;> simp [fs2CharacterProjection,fs2AntiInclusion,
    fs2AntiCharacterMatrix,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,sub_eq_add_neg]

theorem fs2_anti_character_determinant : fs2AntiCharacterMatrix.det=2 := by
  norm_num [fs2AntiCharacterMatrix,Matrix.det_fin_two]

/-- A primitive quotient coordinate is absent from the integral anti-cycle
sublattice. Rational dimension equality does not identify these lattices. -/
theorem fs2_anti_character_not_surjective :
    ¬Function.Surjective (fs2CharacterProjection.comp fs2AntiInclusion) := by
  intro h
  obtain ⟨a,ha⟩ := h ![0,1]
  have hh := congrFun ha 1
  simp [LinearMap.comp_apply,fs2CharacterProjection,fs2AntiInclusion] at hh
  omega

def fs2SmithLeft : Matrix (Fin 2) (Fin 2) ℤ := !![1,-1;0,1]

theorem fs2_smith_left_determinant : fs2SmithLeft.det=1 := by
  norm_num [fs2SmithLeft,Matrix.det_fin_two]

theorem fs2_actual_smith_matrix : fs2SmithLeft*fs2Coedges=Matrix.diagonal ![2,1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [fs2SmithLeft,fs2Coedges,Matrix.mul_apply,Fin.sum_univ_succ]

/-- The actual rank-two coedge energy, in the quotient character frame. -/
def fs2MonodromyGram (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (fs2Coedges.map (Int.castRingHom ℝ)).transpose*
    Matrix.diagonal ![l₁,l₂]*(fs2Coedges.map (Int.castRingHom ℝ))

theorem fs2_monodromy_gram_entries (l₁ l₂ : ℝ) :
    fs2MonodromyGram l₁ l₂=!![4*l₁,2*l₁;2*l₁,l₁+l₂] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fs2MonodromyGram,fs2Coedges,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

theorem fs2_monodromy_gram_determinant (l₁ l₂ : ℝ) :
    (fs2MonodromyGram l₁ l₂).det=4*l₁*l₂ := by
  rw [fs2_monodromy_gram_entries,Matrix.det_fin_two]
  simp
  ring


/-- Exact integral image, not only a determinant or rational rank check. -/
theorem fs2_anti_image_iff (q : Fin 2 → ℤ) :
    q ∈ LinearMap.range (fs2CharacterProjection.comp fs2AntiInclusion) ↔ (2 : ℤ) ∣ q 1 := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a 1,?_⟩
    have hh := congrFun ha 1
    simpa [LinearMap.comp_apply,fs2CharacterProjection,fs2AntiInclusion] using hh.symm
  · rintro ⟨b,hb⟩
    refine ⟨![q 0+b,b],?_⟩
    funext i; fin_cases i <;>
      simp [LinearMap.comp_apply,fs2CharacterProjection,fs2AntiInclusion]
    linarith

def fs2AntiParity : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun q := (q 1 : ZMod 2)
  map_add' a b := by simp
  map_smul' a b := by simp

theorem fs2AntiParity_surjective : Function.Surjective fs2AntiParity := by
  intro y
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective y
  exact ⟨![0,a],ha⟩

theorem fs2_anti_image_eq_parity_kernel :
    LinearMap.range (fs2CharacterProjection.comp fs2AntiInclusion)=LinearMap.ker fs2AntiParity := by
  ext q
  rw [fs2_anti_image_iff,LinearMap.mem_ker]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (q 1) 2).symm

/-- The actual cokernel of the integral anti-cycle embedding into the
character quotient is Z/2; a rational anti-eigenspace would miss this. -/
def fs2AntiCokernelCoordinates :
    ((Fin 2 → ℤ) ⧸ LinearMap.range (fs2CharacterProjection.comp fs2AntiInclusion)) ≃ₗ[ℤ] ZMod 2 :=
  (Submodule.quotEquivOfEq _ _ fs2_anti_image_eq_parity_kernel).trans
    (fs2AntiParity.quotKerEquivOfSurjective fs2AntiParity_surjective)

theorem fs2_anti_cokernel_card :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (fs2CharacterProjection.comp fs2AntiInclusion))=2 := by
  rw [Nat.card_congr fs2AntiCokernelCoordinates.toEquiv]
  simp

end ArithCoh.Parshin.PrymKernelTests
