import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]
def parameterN (t : R) := t^3-t+1
def parameterB (t : R) := t-1
def factorA (n b : R) := n-b-2
def factorC (n b : R) := n-b+2
def factorH (n : R) := n-1
def factorP (n b : R) := (b-1)*n-b+2
def factorM (n b : R) := (b+3)*n-b-2
def squareU (t : R) := t^2-t-1
def squareV (t : R) := t^2+t-1

theorem specialization (t : R) :
    factorA (parameterN t) (parameterB t)=t*(t^2-2) ∧
    factorC (parameterN t) (parameterB t)=(t+2)*(t^2-2*t+2) ∧
    factorH (parameterN t)=t*(t-1)*(t+1) ∧
    factorP (parameterN t) (parameterB t)=(squareU t)^2 ∧
    factorM (parameterN t) (parameterB t)=(squareV t)^2 := by
  unfold factorA factorC factorH factorP factorM parameterN parameterB squareU squareV
  repeat' constructor
  all_goals ring

def planeEquation (n b x y z : R) :=
  n*(x*z-y^2)^2-(x^4+y^4+z^4+b*x^2*z^2)
def cianiEquation (n b u v w : R) :=
  factorA n b*u^4+factorA n b*v^4+factorH n*w^4+
  2*((-n+b-6)*u^2*v^2-n*u^2*w^2+n*v^2*w^2)
def cianiMatrix (n b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![factorA n b,-n+b-6,-n; -n+b-6,factorA n b,n; -n,n,factorH n]

theorem coordinate_change (n b u v w : R) :
    planeEquation n b (u+v) w (u-v)=cianiEquation n b u v w := by
  unfold planeEquation cianiEquation factorA factorH
  ring

theorem ciani_minors (n b : R) :
    (factorA n b)^2-(-n+b-6)^2= -16*factorC n b ∧
    factorA n b*factorH n-n^2= -factorM n b ∧
    (cianiMatrix n b).det=16*factorP n b := by
  simp [cianiMatrix,Matrix.det_fin_three,factorA,factorC,factorH,factorP,factorM]
  repeat' constructor
  all_goals ring

/-- Factorized expression only: identification with a chosen primitive ternary
resultant is a separate obligation. -/
def discriminantCandidate (n b : R) :=
  2^28*(factorA n b)^2*(factorC n b)^2*factorH n*(factorP n b)^4*(factorM n b)^4

/-- Algebraic substitution in the published Ciani expression, with GL3
weight cleared. The published discriminant theorem itself is not a Lean axiom. -/
theorem ciani_normalization_product (n b : R) :
    2^40*factorA n b*factorA n b*factorH n*
      ((-factorM n b)*(-factorM n b)*(-16*factorC n b))^2*
      (cianiMatrix n b).det^4=2^36*discriminantCandidate n b := by
  rw [(ciani_minors n b).2.2]
  unfold discriminantCandidate
  ring

theorem completed_square (n b x y z : R) :
    ((n-1)*y^2-n*x*z)^2-
      ((n-1)*(x^4+z^4)+(n+b*(n-1))*x^2*z^2)=
      (n-1)*planeEquation n b x y z := by
  unfold planeEquation
  ring

theorem completed_square_on_curve {n b x y z : R}
    (h : planeEquation n b x y z=0) :
    ((n-1)*y^2-n*x*z)^2=
      (n-1)*(x^4+z^4)+(n+b*(n-1))*x^2*z^2 := by
  have he := completed_square n b x y z
  rw [h,mul_zero] at he
  exact sub_eq_zero.mp he

theorem y_involution (n b x y z : R) :
    planeEquation n b x (-y) z=planeEquation n b x y z := by
  unfold planeEquation
  ring

theorem quotient_coordinate_invariant (n x y z : R) :
    (n-1)*(-y)^2-n*x*z=(n-1)*y^2-n*x*z := by ring

/-- Nonvanishing is proved for every integer t in the indicated range. -/
theorem specialized_positive {t : ℤ} (ht : 2≤t) :
    0<factorA (parameterN t) (parameterB t) ∧
    0<factorC (parameterN t) (parameterB t) ∧
    0<factorH (parameterN t) ∧
    0<factorP (parameterN t) (parameterB t) ∧
    0<factorM (parameterN t) (parameterB t) := by
  rw [(specialization t).1,(specialization t).2.1,(specialization t).2.2.1,
    (specialization t).2.2.2.1,(specialization t).2.2.2.2]
  have hu : 0<squareU t := by unfold squareU; nlinarith
  have hv : 0<squareV t := by unfold squareV; nlinarith
  repeat' constructor
  · exact mul_pos (by omega) (by nlinarith)
  · exact mul_pos (by omega) (by nlinarith [sq_nonneg (t-1)])
  · exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  · nlinarith
  · nlinarith

end ArithCoh.Parshin.IterationThirtyThree
