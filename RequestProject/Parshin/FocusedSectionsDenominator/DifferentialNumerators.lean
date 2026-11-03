import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Derivatives
open Polynomial

def n1 : ℚ[X] := -48*X
def d1 : ℚ[X] := X^2 -48
def derivativeNumerator1 : ℚ[X] := 48*X^2 +2304

theorem quotient_derivative_numerator1 : n1.derivative*d1-n1*d1.derivative=derivativeNumerator1 := by
  simp [n1,d1,derivativeNumerator1,derivative_add,derivative_sub,
    derivative_mul,derivative_pow,derivative_X,derivative_ofNat,C_ofNat,C_1]
  ring

def n2 : ℚ[X] := -3072*X^3
def d2 : ℚ[X] := X^6 +48*X^4 -2304*X^2 -110592
def derivativeNumerator2 : ℚ[X] := 9216*X^8 +147456*X^6 +7077888*X^4 +1019215872*X^2

theorem quotient_derivative_numerator2 : n2.derivative*d2-n2*d2.derivative=derivativeNumerator2 := by
  simp [n2,d2,derivativeNumerator2,derivative_add,derivative_sub,
    derivative_mul,derivative_pow,derivative_X,derivative_ofNat,C_ofNat,C_1]
  ring

def n3 : ℚ[X] := -X^3 -144*X
def d3 : ℚ[X] := 3*X^2 +48
def derivativeNumerator3 : ℚ[X] := -3*X^4 +288*X^2 -6912

theorem quotient_derivative_numerator3 : n3.derivative*d3-n3*d3.derivative=derivativeNumerator3 := by
  simp [n3,d3,derivativeNumerator3,derivative_add,derivative_sub,
    derivative_mul,derivative_pow,derivative_X,derivative_ofNat,C_ofNat,C_1]
  ring

end ArithCoh.Parshin.FocusedSectionsDenominator.Derivatives
