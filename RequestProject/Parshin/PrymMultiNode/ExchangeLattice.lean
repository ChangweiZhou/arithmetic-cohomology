import RequestProject.Parshin.PrymG3Iteration.QuadraticChart
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Kronecker

namespace ArithCoh.Parshin.PrymMultiNode

/-!
An exchanged integral frame is different from a character frame. The invariant
module below is classified without inverting two. Its actual adjunction has a
factor two. This is a semilinear involution model, not a construction of the
characteristic-two geometric root stack.
-/

section Exchange
variable {A : Type*} [CommRing A] (t : A)
abbrev ExchangeAlgebra := QuadraticAlgebra A t 0

def exchangeGhost : (ExchangeAlgebra t × ExchangeAlgebra t) →ₗ[A]
    (ExchangeAlgebra t × ExchangeAlgebra t) where
  toFun x := (star x.2, star x.1)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

theorem exchangeGhost_involutive : Function.Involutive (exchangeGhost t) := by
  intro x
  simp [exchangeGhost]

def exchangeInvariants := LinearMap.ker (exchangeGhost t - LinearMap.id)

theorem exchange_invariant_iff (x : ExchangeAlgebra t × ExchangeAlgebra t) :
    x ∈ exchangeInvariants t ↔ x.2 = star x.1 := by
  change (exchangeGhost t x - x = 0) ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    exact (congrArg Prod.snd h).symm
  · intro h
    apply Prod.ext <;> simp [exchangeGhost, h]

/-- An actual A-basis of all invariants exists even when two is not a unit. -/
def exchangeInvariantCoordinates : (A × A) ≃ₗ[A] exchangeInvariants t where
  toFun x := ⟨(⟨x.1,x.2⟩, star (⟨x.1,x.2⟩ : ExchangeAlgebra t)),
    (exchange_invariant_iff t _).mpr rfl⟩
  invFun x := (x.val.1.re, x.val.1.im)
  left_inv x := rfl
  right_inv x := by
    apply Subtype.ext
    change ((⟨x.val.1.re,x.val.1.im⟩ : ExchangeAlgebra t),
      star (⟨x.val.1.re,x.val.1.im⟩ : ExchangeAlgebra t)) = x.val
    have hx := (exchange_invariant_iff t x.val).mp x.property
    have hEta : (⟨x.val.1.re,x.val.1.im⟩ : ExchangeAlgebra t) = x.val.1 := rfl
    rw [hEta]
    exact Prod.ext rfl hx.symm
  map_add' x y := by apply Subtype.ext; ext <;> simp [add_comm]
  map_smul' r x := by apply Subtype.ext; ext <;> simp

def exchangeParameter : ExchangeAlgebra t := QuadraticAlgebra.omega

theorem exchange_invariant_inclusion (a b : A) :
    (exchangeInvariantCoordinates t (a,b)).val =
      (algebraMap A (ExchangeAlgebra t) a +
          exchangeParameter t * algebraMap A (ExchangeAlgebra t) b,
       algebraMap A (ExchangeAlgebra t) a -
          exchangeParameter t * algebraMap A (ExchangeAlgebra t) b) := by
  apply Prod.ext <;> ext <;> simp [exchangeInvariantCoordinates,exchangeParameter]

def exchangeAdjunctionMatrix : Matrix (Fin 2) (Fin 2) (ExchangeAlgebra t) :=
  !![1, exchangeParameter t; 1, -exchangeParameter t]

def exchangeAdjunction :
    (Fin 2 → ExchangeAlgebra t) →ₗ[ExchangeAlgebra t]
      (Fin 2 → ExchangeAlgebra t) :=
  (exchangeAdjunctionMatrix t).mulVecLin

/-- This is the scalar extension of the classified invariant inclusion, not
an unrelated matrix with its determinant prescribed. -/
theorem exchangeAdjunction_invariant_inclusion (a b : A) :
    exchangeAdjunction t
        ![algebraMap A (ExchangeAlgebra t) a, algebraMap A (ExchangeAlgebra t) b] =
      ![(exchangeInvariantCoordinates t (a,b)).val.1,
        (exchangeInvariantCoordinates t (a,b)).val.2] := by
  rw [exchange_invariant_inclusion]
  funext i
  fin_cases i <;>
    simp [exchangeAdjunction,exchangeAdjunctionMatrix,Matrix.mulVec,
      sub_eq_add_neg]

theorem exchangeAdjunction_determinant :
    (exchangeAdjunctionMatrix t).det = -(2 : ExchangeAlgebra t) * exchangeParameter t := by
  simp [exchangeAdjunctionMatrix,Matrix.det_fin_two]
  ring

def exchangePacketMatrix (pairs : ℕ) :
    Matrix (Fin 2 × Fin pairs) (Fin 2 × Fin pairs) (ExchangeAlgebra t) :=
  Matrix.blockDiagonal (fun _ : Fin pairs => exchangeAdjunctionMatrix t)

theorem exchangePacket_determinant (pairs : ℕ) :
    (exchangePacketMatrix t pairs).det =
      (-(2 : ExchangeAlgebra t) * exchangeParameter t) ^ pairs := by
  simp [exchangePacketMatrix,Matrix.det_blockDiagonal,exchangeAdjunction_determinant]

theorem genus_three_exchange_determinant :
    (exchangePacketMatrix t 48).det =
      (2 : ExchangeAlgebra t)^48 * algebraMap A (ExchangeAlgebra t) (t^24) := by
  rw [exchangePacket_determinant,mul_pow]
  have h := PrymG3Iteration.nodeParameter_square t
  change exchangeParameter t ^ 2 = algebraMap A (ExchangeAlgebra t) t at h
  have hz : exchangeParameter t ^ 48 =
      algebraMap A (ExchangeAlgebra t) (t^24) := by
    rw [show 48 = 2*24 by decide,pow_mul,h,map_pow]
  rw [hz]
  norm_num

theorem exchangeAdjunction_determinant_in_characteristic_two
    (hTwo : (2 : A) = 0) : (exchangeAdjunctionMatrix t).det = 0 := by
  rw [exchangeAdjunction_determinant]
  have hTwoB : (2 : ExchangeAlgebra t) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap A (ExchangeAlgebra t)) hTwo
  simp [hTwoB]

end Exchange

section FourierFrame
variable {R : Type*} [CommRing R]

def walshOne : Matrix (Fin 2) (Fin 2) R := !![1,1;1,-1]
def walshTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  (walshOne : Matrix _ _ R) ⊗ₖ walshOne
def walshThree :
    Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) R :=
  (walshTwo : Matrix _ _ R) ⊗ₖ walshOne

theorem walshOne_determinant : (walshOne : Matrix _ _ R).det = -2 := by
  simp [walshOne,Matrix.det_fin_two]
  ring

theorem walshTwo_determinant : (walshTwo : Matrix _ _ R).det = 2^4 := by
  rw [walshTwo,Matrix.det_kronecker,walshOne_determinant]
  norm_num

theorem walshThree_determinant : (walshThree : Matrix _ _ R).det = 2^12 := by
  rw [walshThree,Matrix.det_kronecker,walshTwo_determinant,walshOne_determinant]
  norm_num

end FourierFrame
end ArithCoh.Parshin.PrymMultiNode
