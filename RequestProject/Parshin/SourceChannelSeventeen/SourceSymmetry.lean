import RequestProject.Parshin.FocusedSectionsDenominator.EllipticSections
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Symmetry
variable {K : Type*} [Field K] [CharZero K]
def f0 (x : K) := x^4-8*x^3-16*x-4
def plane (k X Y Z : K) := (k*X*Z-Y^2)^2-(X^4-8*X^3*Z-16*X*Z^3-4*Z^4)
def A (z x : K) := ((z-4)*x+8)*(4*x+z+4)
def R (z x : K) := (z+16)*x^4+8*(z-4)*x^3-48*x^2+16*(z+4)*x-4*z+64

theorem source_quarter_turn (i k X Y Z : K) (hi : i^2 = -1) :
    plane (-i*k) (-2*Z) ((1+i)*Y) X = -4*plane k X Y Z := by
  unfold plane
  linear_combination (4*X^2*Z^2*k^2-8*X*Y^2*Z*k+Y^4*i^2+5*Y^4+i*(-4*X*Y^2*Z*k+4*Y^4) : K)*hi

theorem source_parameter_covariance (z : K) :
    FocusedSectionsDenominator.Sections.source (-z) = -FocusedSectionsDenominator.Sections.source z := by
  unfold FocusedSectionsDenominator.Sections.source
  ring

theorem eta_invariant (z : K) :
    FocusedSectionsDenominator.Sections.eta (-z)=FocusedSectionsDenominator.Sections.eta z := by
  unfold FocusedSectionsDenominator.Sections.eta
  ring

theorem prym_sextic_covariance (z x : K) (hx : x ≠ 0) :
    x^6*A (-z) (-2/x)*R (-z) (-2/x)= -8*A z x*R z x := by
  unfold A R
  field_simp
  ring

theorem prym_ordinate_scalar (i : K) (hi : i^2 = -1) :
    (2*(1+i))^2=8*i := by linear_combination 4*hi

def N (z : K) : Matrix (Fin 2) (Fin 2) K := !![-2*z,z-12;2*z+24,2*z]
def J : Matrix (Fin 2) (Fin 2) K := !![0,1;-2,0]
theorem rm_intertwining (z : K) : N (-z)*J=J*N z := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [N,J,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def signSwap : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,-1;0,1,0;-1,0,0]
theorem ordered_prym_sign_determinant : signSwap.det = -1 := by
  norm_num [signSwap,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
theorem allowable_cover_sign (x1 x2 x3 f h g : K)
    (h1 : x1*x2=f) (h2 : x2^2+x1*x3=h) (h3 : x2*x3=g) :
    (-x3)*x2= -g ∧ x2^2+(-x3)*(-x1)=h ∧ x2*(-x1)= -f := by
  constructor
  · linear_combination -h3
  constructor
  · linear_combination h2
  · linear_combination -h1

theorem quadratic_net_covariance (q1 q2 q3 t : K) (ht : t ≠ 0) :
    4*q3-4*t*q2+t^2*q1=t^2*(q1+2*(-2/t)*q2+(-2/t)^2*q3) := by
  field_simp
  ring

open FocusedSectionsDenominator.Sections
theorem R1_x_covariance (z : K) : x1 (-z)= -x1 z := by unfold x1; ring
theorem R1_y_covariance (i z k : K) : y1 (-z) (-i*k)= -i*y1 z k := by unfold y1; ring
theorem R2_x_covariance (z : K) : x2 (-z)= -x2 z := by unfold x2; ring
theorem R2_y_covariance (i z k : K) : y2 (-z) (-i*k)= i*y2 z k := by unfold y2; ring

def quotientX (x e : K) := (e+x^2-4*x)/2
def quotientY (x e : K) := (e+x^2-4*x-8)*(1-x/2)+10
theorem quotient_equation (x e : K) (he : e^2=f0 x) :
    (quotientY x e)^2=(quotientX x e)^3+9*quotientX x e := by
  unfold quotientX quotientY f0 at *
  linear_combination (-e/8-x^2/8+x/2+1 : K)*he
end ArithCoh.Parshin.SourceChannelSeventeen.Symmetry
