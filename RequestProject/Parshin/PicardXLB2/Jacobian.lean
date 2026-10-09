import RequestProject.Parshin.PicardXLB2.Syzygies
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- Variables are z,q,u,v. C is the actual polynomial (1-q²)H(z). -/
def implicitC (alpha beta : R) : MvPolynomial (Fin 4) R :=
  (1-X 1^2)*(X 0^2+C alpha*X 0+C beta)

def implicitEquations (alpha beta : R) : Fin 2 → MvPolynomial (Fin 4) R :=
  ![X 0*implicitC alpha beta^2-X 2^3,
    X 1-implicitC alpha beta^2*X 3^3]

def implicitJacobian (alpha beta : R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => eval (fun _ => 0) (pderiv (Fin.castLE (by decide) j) (implicitEquations alpha beta i))

/-- Actual evaluated formal derivatives, rather than a stipulated matrix. -/
theorem implicit_jacobian_at_node (alpha beta : R) :
    implicitJacobian alpha beta=!![beta^2,0;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [implicitJacobian,implicitEquations,implicitC,pderiv_mul,pderiv_pow,pderiv_X]

theorem implicit_jacobian_determinant (alpha beta : R) :
    (implicitJacobian alpha beta).det=beta^2 := by
  rw [implicit_jacobian_at_node]
  simp [Matrix.det_fin_two]

theorem implicit_jacobian_unit (alpha : R) (beta : Rˣ) :
    IsUnit (implicitJacobian alpha (beta:R)).det := by
  rw [implicit_jacobian_determinant]
  exact beta.isUnit.pow 2

def tailSpecialPolynomial (beta : R) : MvPolynomial (Fin 2) R :=
  X 1^3-C beta*(X 0^2-1)

lemma tail_special_partials (beta x y : R) :
    eval ![x,y] (pderiv 0 (tailSpecialPolynomial beta)) = -2*beta*x ∧
    eval ![x,y] (pderiv 1 (tailSpecialPolynomial beta)) = 3*y^2 := by
  constructor <;>
    simp [tailSpecialPolynomial,pderiv_mul,pderiv_pow,pderiv_X] <;> ring

/-- Pointwise nonvanishing on the actual special-tail polynomial. Scheme
smoothness, projective completion and genus are not consequences claimed here. -/
theorem tail_special_jacobian {K : Type*} [Field K] (beta x y : K)
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (hb : beta≠0)
    (he : eval ![x,y] (tailSpecialPolynomial beta)=0) :
    ¬(eval ![x,y] (pderiv 0 (tailSpecialPolynomial beta))=0 ∧
      eval ![x,y] (pderiv 1 (tailSpecialPolynomial beta))=0) := by
  rintro ⟨hx,hy⟩
  rw [(tail_special_partials beta x y).1] at hx
  rw [(tail_special_partials beta x y).2] at hy
  have hx0 : x=0 := (mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr h2) hb)
  have hy0 : y=0 := (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hy).resolve_left h3)
  simp [tailSpecialPolynomial,hx0,hy0] at he
  exact hb he

def infinityPolynomial (t : R) : MvPolynomial (Fin 2) R :=
  X 1-X 0^4-X 0*X 1^3-C t*X 1^4

theorem infinity_partial_unit (t : R) :
    eval (fun _ => 0) (pderiv 1 (infinityPolynomial t))=1 := by
  simp [infinityPolynomial,pderiv_mul,pderiv_pow,pderiv_X]

end ArithCoh.Parshin.PicardXLB2
