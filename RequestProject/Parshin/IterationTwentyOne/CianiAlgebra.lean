import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual coordinate algebra of the modified double-conic family. The
factorized expression is a candidate until an actual discriminant is identified. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyOne
variable {R : Type*} [CommRing R]

def doubleConic (n x y z : R) : R := n*(x*z-y^2)^2-(x^4+y^4+z^4)
def ciani (n u v w : R) : R :=
  (n-2)*u^4+(n-2)*v^4+(n-1)*w^4+
    2*((-n-6)*u^2*v^2+(-n)*u^2*w^2+n*v^2*w^2)
def cianiMatrix (n : R) : Matrix (Fin 3) (Fin 3) R :=
  !![n-2,-n-6,-n; -n-6,n-2,n; -n,n,n-1]

theorem actual_coordinate_change (n u v w : R) :
    doubleConic n (u+v) w (u-v)=ciani n u v w := by
  unfold doubleConic ciani
  ring

def coordinateChange : Matrix (Fin 3) (Fin 3) R := !![1,1,0;0,0,1;1,-1,0]
theorem coordinate_change_det : (coordinateChange (R:=R)).det=2 := by
  simp [coordinateChange,Matrix.det_fin_three]
  ring

theorem ciani_minors (n : R) :
    (n-2)*(n-1)-n^2=2-3*n ∧
    (n-2)*(n-1)-(-n)^2=2-3*n ∧
    (n-2)^2-(-n-6)^2= -16*(n+2) ∧
    (cianiMatrix n).det= -16*(n-2) := by
  simp [cianiMatrix,Matrix.det_fin_three]
  repeat' constructor
  all_goals ring

/-- This is not defined to be the actual primitive discriminant. -/
def planeDiscriminantCandidate (n : R) : R :=
  2^28*(n-2)^6*(n-1)*(3*n-2)^4*(n+2)^2

theorem ciani_factor_product (n : R) :
    2^4*(n-2)*(n-2)*(n-1)*
      ((2-3*n)*(2-3*n)*(-16*(n+2)))^2*(cianiMatrix n).det^4=
      planeDiscriminantCandidate n := by
  rw [(ciani_minors n).2.2.2]
  unfold planeDiscriminantCandidate
  ring

/-- Conditional normalization gate; the Ciani discriminant/GL3 comparison is
an explicit geometric invariant input, not a newly defined discriminant. -/
theorem primitive_discriminant_of_ciani {n disc : R}
    (hcomparison : disc=2^4*(n-2)*(n-2)*(n-1)*
      ((2-3*n)*(2-3*n)*(-16*(n+2)))^2*(cianiMatrix n).det^4) :
    disc=planeDiscriminantCandidate n := hcomparison.trans (ciani_factor_product n)

theorem fermat_candidate_constant : planeDiscriminantCandidate (0:ℤ)= -2^40 := by
  norm_num [planeDiscriminantCandidate]

def octic (x : R) : R := x^8+x^4+1
def octicDerivative (x : R) : R := 8*x^7+4*x^3

/-- Integer Bezout certificate, requiring 12 to be nonzero to rule out
multiple roots; no computer gcd is trusted. -/
theorem octic_bezout (x : R) :
    (12-8*x^4)*octic x+(x^5-x)*octicDerivative x=12 := by
  unfold octic octicDerivative
  ring

theorem octic_no_multiple_root {K : Type*} [Field K] (h12 : (12:K)≠0) (x : K) :
    ¬(octic x=0 ∧ octicDerivative x=0) := by
  rintro ⟨hf,hd⟩
  have h := octic_bezout x
  rw [hf,hd] at h
  simp only [mul_zero,zero_add] at h
  exact h12 h.symm

def actualOctic : Polynomial R := Polynomial.X^8+Polynomial.X^4+1

theorem actual_octic_derivative (x : R) :
    (actualOctic (R:=R)).eval x=octic x ∧
    (actualOctic (R:=R)).derivative.eval x=octicDerivative x := by
  simp [actualOctic,octic,octicDerivative,Polynomial.derivative_pow]

theorem actual_octic_no_multiple_root {K : Type*} [Field K]
    (h12 : (12:K)≠0) (x : K) :
    ¬((actualOctic (R:=K)).eval x=0 ∧ (actualOctic (R:=K)).derivative.eval x=0) := by
  rw [(actual_octic_derivative x).1,(actual_octic_derivative x).2]
  exact octic_no_multiple_root h12 x

theorem conic_restriction (u v : R) :
    (u^2)*(v^2)-(u*v)^2=0 ∧
    (u^2)^4+(u*v)^4+(v^2)^4=u^8+u^4*v^4+v^8 := by constructor <;> ring

/-- Correct elimination Jacobian, with the weighted equation residual retained. -/
theorem weighted_jacobian_identity (s x y w : R) :
    2*(x-y^2)*(-2*y)-s^2*(4*y^3)=
      s*(2*w*(-2*y)-s*(4*y^3))+2*(-2*y)*(x-y^2-s*w) := by ring

theorem weighted_jacobian_on_family {s x y w : R} (hf : x-y^2=s*w) :
    2*(x-y^2)*(-2*y)-s^2*(4*y^3)=s*(2*w*(-2*y)-s*(4*y^3)) := by
  rw [weighted_jacobian_identity]
  rw [hf,sub_self,mul_zero,add_zero]

/-- No odd denominator-prime defect arises from the reduced equation itself. -/
theorem denominator_reduction {n x y z : R} (hn : n=0) :
    doubleConic n x y z= -(x^4+y^4+z^4) := by simp [doubleConic,hn]

end ArithCoh.Parshin.IterationTwentyOne
