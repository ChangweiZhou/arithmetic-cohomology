import Mathlib.FieldTheory.Separable
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.ArithmeticWeierstrassContact
open Polynomial
variable {R : Type*} [CommRing R]
def branchPolynomial (r : R) : R[X] :=
  X*(X-1)*(X-2)*(X-3)*(X-4)+C (r^2)
lemma branch_expansion (r : R) : branchPolynomial r =
    X^5-10*X^4+35*X^3-50*X^2+24*X+C (r^2) := by
  unfold branchPolynomial
  ring
lemma marked_point (r : R) : (branchPolynomial r).eval 0 = r^2 := by
  simp [branchPolynomial]
lemma derivative_at_mark (r : R) : (branchPolynomial r).derivative.eval 0 = 24 := by
  rw [branch_expansion]
  simp only [derivative_add,derivative_sub,derivative_C,derivative_mul,derivative_pow,derivative_X]
  simp
lemma second_derivative_at_mark (r : R) :
    (branchPolynomial r).derivative.derivative.eval 0 = -100 := by
  rw [branch_expansion]
  simp only [derivative_add,derivative_sub,derivative_C,derivative_mul,derivative_pow,derivative_X]
  simp
  ring
lemma reduction (m : ℕ) (hm : 0<m) :
    branchPolynomial ((5:ZMod 5)^m) = X^5-X := by
  have hp : (5:ZMod 5)^m=0 := by
    have hz : (5:ZMod 5)=0 := by decide
    rw [hz,zero_pow hm.ne']
  rw [hp,branch_expansion]
  have h10 : (10:(ZMod 5)[X])=0 := by
    rw [←C_ofNat 10]
    have h : (10:ZMod 5)=0 := by decide
    rw [h,map_zero]
  have h35 : (35:(ZMod 5)[X])=0 := by
    rw [←C_ofNat 35]
    have h : (35:ZMod 5)=0 := by decide
    rw [h,map_zero]
  have h50 : (50:(ZMod 5)[X])=0 := by
    rw [←C_ofNat 50]
    have h : (50:ZMod 5)=0 := by decide
    rw [h,map_zero]
  have h24 : (24:(ZMod 5)[X])= -1 := by
    rw [←C_ofNat 24]
    have h : (24:ZMod 5)= -1 := by decide
    rw [h,map_neg,map_one]
  simp [h10,h35,h50,h24,sub_eq_add_neg]
lemma reduction_derivative : ((X^5-X : (ZMod 5)[X]).derivative) = -1 := by
  rw [derivative_sub,derivative_X_pow,derivative_X]
  have h : (5:ZMod 5)=0 := ZMod.natCast_self 5
  simp [h]
lemma reduction_separable (m : ℕ) (hm : 0<m) :
    (branchPolynomial ((5:ZMod 5)^m)).Separable := by
  rw [reduction m hm,separable_def',reduction_derivative]
  exact ⟨0,-1,by simp⟩
/-- The standard infinity chart after u=1/x, v=y/x^3. -/
def infinityPolynomial (r : R) : R[X] :=
  X*(1-X)*(1-2*X)*(1-3*X)*(1-4*X)+C (r^2)*X^6
lemma infinity_point (r : R) : (infinityPolynomial r).eval 0=0 := by
  simp [infinityPolynomial]
lemma infinity_derivative (r : R) : (infinityPolynomial r).derivative.eval 0=1 := by
  simp [infinityPolynomial]
end ArithCoh.Parshin.ArithmeticWeierstrassContact
