import RequestProject.Parshin.IterationThirteen.OneNode
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen
open Polynomial
variable {R : Type*} [CommRing R]

def smoothing (t x y z : R) : R := node x y z+t*x^2*y^2
def smoothingDx (t x y z : R) : R := nodeDx x y z+2*t*x*y^2
def smoothingDy (t x y z : R) : R := nodeDy x y z+2*t*x^2*y
def criticalH (q t : R) : R := (4+2*t)*q^2-3*q-1
def criticalPolynomial (t : R) : Polynomial R := C (4+2*t)*X^2-3*X-1

def smoothingPolynomial (t : R) : MvPolynomial (Fin 3) R :=
  nodePolynomial+MvPolynomial.C t*MvPolynomial.X 0^2*MvPolynomial.X 1^2

theorem actual_smoothing_partials (t x y z : R) :
    MvPolynomial.eval ![x,y,z] (smoothingPolynomial t)=smoothing t x y z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (smoothingPolynomial t))=smoothingDx t x y z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (smoothingPolynomial t))=smoothingDy t x y z := by
  simp [smoothingPolynomial,nodePolynomial,smoothing,smoothingDx,smoothingDy,
    node,nodeDx,nodeDy]
  constructor <;> ring

theorem node_expansion (u v : R) :
    node (1+u) (1+v) 1=5*(u^2-u*v+v^2)+
      (u+v)*(4*u^2-5*u*v+4*v^2)+u^4+v^4 := by
  unfold node
  ring

def nodeHessian : Matrix (Fin 2) (Fin 2) R := !![10,-5; -5,10]

theorem actual_hessian :
    MvPolynomial.eval (![1,1,1] : Fin 3 → R)
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 nodePolynomial))=10 ∧
    MvPolynomial.eval (![1,1,1] : Fin 3 → R)
      (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 nodePolynomial))= -5 ∧
    MvPolynomial.eval (![1,1,1] : Fin 3 → R)
      (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 nodePolynomial))=10 := by
  have hnat (i : Fin 3) (n : ℕ) :
      MvPolynomial.pderiv i (n : MvPolynomial (Fin 3) R)=0 := by
    change MvPolynomial.pderiv i (MvPolynomial.C (n:R))=0
    exact MvPolynomial.pderiv_C
  have h20 : (2:Fin 3)≠0 := by decide
  have h21 : (2:Fin 3)≠1 := by decide
  have h10 : (1:Fin 3)≠0 := by decide
  have hc0 : MvPolynomial.pderiv 0 (4 : MvPolynomial (Fin 3) R)=0 := by
    change MvPolynomial.pderiv 0 (MvPolynomial.C (4:R))=0
    exact MvPolynomial.pderiv_C
  have hc1 : MvPolynomial.pderiv 1 (4 : MvPolynomial (Fin 3) R)=0 := by
    change MvPolynomial.pderiv 1 (MvPolynomial.C (4:R))=0
    exact MvPolynomial.pderiv_C
  norm_num [nodePolynomial,hnat,hnat 0 4,hnat 1 4,h20,h21,h10,Pi.single_apply,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail]
  norm_num [hc0,hc1]

theorem nodeHessian_det : (nodeHessian : Matrix (Fin 2) (Fin 2) R).det=75 := by
  simp [nodeHessian,Matrix.det_fin_two]
  ring

theorem nodeHessian_nonsingular {K : Type*} [Field K]
    (h3 : (3:K)≠0) (h5 : (5:K)≠0) :
    (nodeHessian : Matrix (Fin 2) (Fin 2) K).det≠0 := by
  rw [nodeHessian_det]
  convert mul_ne_zero h3 (pow_ne_zero 2 h5) using 1 <;> norm_num

theorem diagonal_critical (q t : R) :
    smoothingDx t q q 1=q*criticalH q t ∧
    smoothingDy t q q 1=q*criticalH q t := by
  unfold smoothingDx smoothingDy nodeDx nodeDy criticalH
  constructor <;> ring

theorem critical_value_identity (q t : R) :
    2*smoothing t q q 1=2-q^2*(q+1)+q^2*criticalH q t := by
  unfold smoothing node criticalH
  ring

theorem critical_taylor (q t : R) :
    criticalH q t=(q-1)*(4*q+1)+2*t*q^2 ∧
    smoothing t q q 1=t*q^4+(q-1)^2*(2*q^2+2*q+1) := by
  unfold criticalH smoothing node
  constructor <;> ring

theorem critical_derivative_at_node :
    (criticalPolynomial (0:R)).eval 1=0 ∧
    (criticalPolynomial (0:R)).derivative.eval 1=5 := by
  norm_num [criticalPolynomial,derivative_mul,derivative_pow]

theorem parameter_direction :
    (C (node (1:R) 1 1)+X*(C (1:R))).derivative.eval 0=1 := by
  simp

def adaptedFrame : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,1; 1,0,-1; 0,1,-1]

theorem adaptedFrame_det : adaptedFrame.det=1 := by
  decide

theorem adaptedFrame_apply (x y z : R) :
    (adaptedFrame.map (Int.castRingHom R)).mulVec ![x,y,z]=![z,x-z,y-z] := by
  ext i
  fin_cases i <;> simp [adaptedFrame,Matrix.mulVec,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

end ArithCoh.Parshin.IterationThirteen
