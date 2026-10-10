import RequestProject.Parshin.Petri_branch_2.Discriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

def specialInX (y : R) : R[X] := C (y^4)-C (4*y^2)*X-(X^2-1)^2

/-- Actual formal derivatives of the scaled special equation. -/
theorem derivative_x (x y : R) : (specialInX y).derivative.eval x=
    -4*y^2-4*x^3+4*x := by
  simp [specialInX,derivative_pow,eval_pow,eval_sub,eval_add,eval_mul]
  ring

theorem derivative_y (x y : R) : (specialPolynomial x).derivative.eval y=
    4*y^3-8*x*y := by
  simp [specialPolynomial,IterationForty.quartic,derivative_pow,
    eval_pow,eval_sub,eval_add,eval_mul]
  ring

theorem second_x (x y : R) : (specialInX y).derivative.derivative.eval x=4-12*x^2 := by
  simp [specialInX,derivative_pow,derivative_mul,
    eval_pow,eval_sub,eval_add,eval_mul]
  ring

theorem second_y (x y : R) : (specialPolynomial x).derivative.derivative.eval y=12*y^2-8*x := by
  simp [specialPolynomial,IterationForty.quartic,derivative_pow,derivative_mul,
    eval_pow,eval_sub,eval_add,eval_mul]
  ring

/-- The other four listed intersections are critical points of the actual
formal partial polynomials, over any ring containing a square root of -1. -/
theorem other_critical_points (i : R) (hi : i^2=-1) :
    (specialInX (1-i)).derivative.eval (-i)=0 ∧
    (specialPolynomial (-i)).derivative.eval (1-i)=0 ∧
    (specialInX (1+i)).derivative.eval i=0 ∧
    (specialPolynomial i).derivative.eval (1+i)=0 ∧
    (specialInX (-1-i)).derivative.eval i=0 ∧
    (specialPolynomial i).derivative.eval (-1-i)=0 ∧
    (specialInX (-1+i)).derivative.eval (-i)=0 ∧
    (specialPolynomial (-i)).derivative.eval (-1+i)=0 := by
  simp only [derivative_x,derivative_y]
  constructor
  · linear_combination 4*(i-1)*hi
  constructor
  · linear_combination 4*(1-i)*hi
  constructor
  · linear_combination -4*(i+1)*hi
  constructor
  · linear_combination 4*(1+i)*hi
  constructor
  · linear_combination -4*(i+1)*hi
  constructor
  · linear_combination -4*(1+i)*hi
  constructor
  · linear_combination 4*(i-1)*hi
  · linear_combination -4*(1-i)*hi

def hessianDet (x y : R) : R := (4-12*x^2)*(12*y^2-8*x)-(-8*y)^2

/-- The two rational intersections are critical with invertible Hessian
whenever the displayed scalar is a unit. -/
theorem rational_nodes :
    (specialInX (0:R)).derivative.eval (-1)=0 ∧
    (specialPolynomial (-1:R)).derivative.eval 0=0 ∧
    hessianDet (-1:R) 0=-64 ∧
    (specialInX (0:R)).derivative.eval 1=0 ∧
    (specialPolynomial (1:R)).derivative.eval 0=0 ∧ hessianDet (1:R) 0=64 := by
  simp only [derivative_x,derivative_y,hessianDet]
  norm_num

theorem other_hessians (i : R) (hi : i^2=-1) :
    hessianDet (-i) (1-i)=-128*i ∧ hessianDet i (1+i)=128*i ∧
    hessianDet i (-1-i)=128*i ∧ hessianDet (-i) (-1+i)=-128*i := by
  unfold hessianDet
  constructor
  · linear_combination (-144*i^2+192*i-16)*hi
  constructor
  · linear_combination (-144*i^2-192*i-16)*hi
  constructor
  · linear_combination (-144*i^2-192*i-16)*hi
  · linear_combination (-144*i^2+192*i-16)*hi

end ArithCoh.Parshin.Petri_branch_2
