import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.KummerStrictLoss.Poles
variable {R : Type*} [CommRing R]
def numerator (x : R) := -3*(x^2-16*x-48)^2*(x^2+16*x-48)^2
def denominator (x : R) := 64*x*(x^2-48)*(x^2+16)*(x^2+144)
def pole (x : R) := x*(x^2-48)*(x^2+16)*(x^2+144)
def poleDerivative (x : R) := 7*x^6+560*x^4-16128*x^2-110592
def numdenA (x : R) := (107968)*x^6+(12179456)*x^4+(-574373888)*x^2+(-12884901888)
def numdenB (x : R) := (5061)*x^7+(-3558864)*x^5+(647354112)*x^3+(-7566028800)*x
theorem numden_bezout (x : R) : numdenA x*numerator x+numdenB x*denominator x=(2:R)^48*3^6 := by
  simp only [numdenA,numdenB,numerator,denominator]
  ring
def simpleA (x : R) := (-3283)*x^5+(-250880)*x^3+(8166144)*x
def simpleB (x : R) := (469)*x^6+(50848)*x^4+(-2661120)*x^2+(-37748736)
theorem simple_bezout (x : R) : simpleA x*pole x+simpleB x*poleDerivative x=(2:R)^34*3^5 := by
  simp only [simpleA,simpleB,pole,poleDerivative]
  ring
theorem numden_no_common_zero {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (x : F) :
    ¬(numerator x=0 ∧ denominator x=0) := by
  intro h
  have hb := numden_bezout x
  rw [h.1,h.2,mul_zero,mul_zero,zero_add] at hb
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3) hb.symm

theorem simple_no_common_zero {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (x : F) :
    ¬(pole x=0 ∧ poleDerivative x=0) := by
  intro h
  have hb := simple_bezout x
  rw [h.1,h.2,mul_zero,mul_zero,zero_add] at hb
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3) hb.symm

open Polynomial
def numPoly : ℚ[X] := numerator X
def denPoly : ℚ[X] := denominator X
def polePoly : ℚ[X] := pole X

theorem numerator_degree : numPoly.natDegree=8 := by unfold numPoly numerator; compute_degree!
theorem denominator_degree : denPoly.natDegree=7 := by unfold denPoly denominator; compute_degree!
theorem pole_degree : polePoly.natDegree=7 := by unfold polePoly pole; compute_degree!
theorem derivative_identification : polePoly.derivative=poleDerivative (X:ℚ[X]) := by
  simp [polePoly,pole,poleDerivative,Polynomial.derivative_mul,Polynomial.derivative_pow]
  simp only [map_ofNat]
  ring

theorem coordinates_coprime : IsCoprime numPoly denPoly := by
  refine ⟨C (1/((2:ℚ)^48*3^6))*numdenA X,C (1/((2:ℚ)^48*3^6))*numdenB X,?_⟩
  calc
    _=C (1/((2:ℚ)^48*3^6))*((2:ℚ[X])^48*3^6) := by
      unfold numPoly denPoly
      linear_combination C (1/((2:ℚ)^48*3^6))*numden_bezout (X:ℚ[X])
    _=1 := by
      norm_num
      rw [← Polynomial.C_ofNat,← map_mul]
      norm_num

theorem pole_derivative_coprime : IsCoprime polePoly polePoly.derivative := by
  refine ⟨C (1/((2:ℚ)^34*3^5))*simpleA X,C (1/((2:ℚ)^34*3^5))*simpleB X,?_⟩
  rw [derivative_identification]
  calc
    _=C (1/((2:ℚ)^34*3^5))*((2:ℚ[X])^34*3^5) := by
      unfold polePoly
      linear_combination C (1/((2:ℚ)^34*3^5))*simple_bezout (X:ℚ[X])
    _=1 := by
      norm_num
      rw [← Polynomial.C_ofNat,← map_mul]
      norm_num
end ArithCoh.Parshin.KummerStrictLoss.Poles
