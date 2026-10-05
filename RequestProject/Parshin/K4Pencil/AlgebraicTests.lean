module
public import RequestProject.Parshin.K4Pencil.BadSupport
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.K4Pencil
variable {K : Type*} [Field K]

def affineHessian (n x y : K) :=
  (12*x^2+2*n*y)*(24*y^2+2*n*x)-n^2*(2*x+2*y+1)^2

theorem hessian_clearing {y : K} (ha : a y ≠ 0) (hb : b y ≠ 0)
    (hy : y ≠ 0) (h1 : y-1 ≠ 0) :
    y^2*(y-1)^2*(a y)^2*(b y)^2*affineHessian (Ncoord y) (Xcoord y) y =
      hessianNumerator y := by
  unfold affineHessian Ncoord Xcoord U hessianNumerator
  field_simp [ha,hb,hy,h1]
  unfold a b
  ring

theorem parameter_direction {y : K} (ha : a y ≠ 0) :
    infinityForm (Xcoord y) y 1 = -b y*y^2*(3-2*y^3)/(a y)^2 := by
  unfold infinityForm Xcoord
  field_simp [ha]
  unfold a b
  ring

theorem critical_derivative_eval (y : K) :
    ((q (Polynomial.X:K[X])).derivative).eval y = criticalDerivative y := by
  simp [q,criticalDerivative]
  <;> ring

theorem parameter_derivative_eval (n : K) :
    ((D (Polynomial.X:K[X])).derivative).eval n = parameterDerivative n := by
  simp [D,parameterDerivative]
  <;> ring
end ArithCoh.Parshin.K4Pencil
