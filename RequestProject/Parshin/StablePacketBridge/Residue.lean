import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.StablePacketBridge
open Polynomial

def branchOctic : (ZMod 5)[X] := X^8+X^4+1

/-- Explicit Bezout certificate in the actual residue polynomial ring. -/
theorem branch_bezout :
    (X^4+1 : (ZMod 5)[X])*branchOctic+
      (-2*X^5+2*X)*(3*X^7+4*X^3)=1 := by
  unfold branchOctic
  have h5 : (5 : (ZMod 5)[X])=0 := by
    change C (5 : ZMod 5)=0
    rw [show (5 : ZMod 5)=0 by decide]
    simp
  have h10 : (10 : (ZMod 5)[X])=0 := by
    change C (10 : ZMod 5)=0
    rw [show (10 : ZMod 5)=0 by decide]
    simp
  ring_nf
  rw [h10,h5]
  ring

lemma branch_derivative : derivative branchOctic=3*X^7+4*X^3 := by
  have h7 : (C (7 : ZMod 5) : (ZMod 5)[X])=2 := by
    rw [show (7 : ZMod 5)=2 by decide]
    exact Polynomial.C_ofNat 2
  have h3 : (C (3 : ZMod 5) : (ZMod 5)[X])=3 := Polynomial.C_ofNat 3
  simp [branchOctic,h7,h3]
  ring

/-- The characteristic-five branch polynomial and its actual derivative are coprime.
This is a polynomial separability certificate, not yet a smooth scheme theorem. -/
theorem branch_coprime : IsCoprime branchOctic (derivative branchOctic) := by
  rw [branch_derivative]
  exact ⟨X^4+1,-2*X^5+2*X,branch_bezout⟩

end ArithCoh.Parshin.StablePacketBridge
