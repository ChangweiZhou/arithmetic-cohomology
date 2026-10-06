module
public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Derivative
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMixed
open Polynomial

/-- The potentially-good coordinate change is a polynomial identity.
Constructing the resulting smooth proper double cover remains geometric. -/
theorem seven_cluster_rescaling {R : Type*} [CommRing R] (z : R) :
    ((7*z)-1)*(∏ k : Fin 7, ((7*z)-7*(k.val : R)))=
      7^7*((7*z)-1)*(∏ k : Fin 7, (z-(k.val : R))) := by
  simp [Fin.prod_univ_succ]
  ring

theorem special_affine_polynomial :
    ((7 : Polynomial (ZMod 7))*X-1)*(∏ k : Fin 7, (X-C (k.val : ZMod 7)))=X-X^7 := by
  have h7 : (7 : Polynomial (ZMod 7))=0 := by
    calc (7 : Polynomial (ZMod 7)) = C (7 : ZMod 7) := (map_natCast C 7).symm
         _ = C 0 := congrArg C (by decide : (7 : ZMod 7)=0)
         _ = 0 := map_zero C
  simp [Fin.prod_univ_succ]
  linear_combination (X^8-21*X^7+178*X^6-760*X^5+1729*X^4-1996*X^3+972*X^2-103*X)*h7

theorem special_derivative : derivative (X-X^7 : Polynomial (ZMod 7))=1 := by
  rw [derivative_sub,derivative_X,derivative_pow]
  have h7 : (7 : ZMod 7)=0 := by decide
  simp [h7]

/-- A Bezout certificate for the special affine branch divisor and its
 derivative: it detects simple roots over every extension field. -/
theorem special_derivative_coprime : IsCoprime (X-X^7 : Polynomial (ZMod 7))
    (derivative (X-X^7 : Polynomial (ZMod 7))) := by
  rw [special_derivative]
  exact isCoprime_one_right

theorem infinity_simple_root :
    (((7 : Polynomial (ZMod 7))-X)*(∏ k : Fin 7, (1-C (k.val : ZMod 7)*X))).coeff 0 = 0 ∧
    (((7 : Polynomial (ZMod 7))-X)*(∏ k : Fin 7, (1-C (k.val : ZMod 7)*X))).coeff 1 = -1 := by
  have h7 : (7 : Polynomial (ZMod 7))=0 := by
    calc (7 : Polynomial (ZMod 7)) = C (7 : ZMod 7) := (map_natCast C 7).symm
         _ = C 0 := congrArg C (by decide : (7 : ZMod 7)=0)
         _ = 0 := map_zero C
  rw [h7,zero_sub,neg_mul]
  simp [Fin.prod_univ_succ,mul_coeff_zero,coeff_X_mul]

theorem node_smoothing_identity {R : Type*} [CommRing R] (x y a b c : R)
    (hc : 2*c=a+b) (hy : y^2=(x-a)*(x-b)) :
    4*((y+x-c)*(y-x+c))=-(a-b)^2 := by
  linear_combination 4*hy+(4*x-2*c-a-b)*hc
end ArithCoh.Parshin.PrymMixed
