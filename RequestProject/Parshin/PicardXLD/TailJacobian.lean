import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLD
variable {k : Type*} [Field k]

def tailPlane (beta : k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1^3-MvPolynomial.C beta*MvPolynomial.X 0^2*MvPolynomial.X 2+
    MvPolynomial.C beta*MvPolynomial.X 2^3

lemma tail_plane_eval (beta x y z : k) :
    MvPolynomial.eval ![x,y,z] (tailPlane beta)=y^3-beta*x^2*z+beta*z^3 := by
  simp [tailPlane]

lemma tail_plane_partials (beta x y z : k) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (tailPlane beta))=-2*beta*x*z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (tailPlane beta))=3*y^2 ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 (tailPlane beta))=
      -beta*x^2+3*beta*z^2 := by
  simp [tailPlane,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X]
  constructor <;> ring

/-- Actual homogeneous Jacobian nonvanishing, including the point at infinity.
The theorem is pointwise algebra, not a constructed smooth projective scheme. -/
theorem tail_projective_jacobian (beta : k) (hb : beta≠0)
    (h2 : (2:k)≠0) (h3 : (3:k)≠0) (x y z : k)
    (hp : x≠0 ∨ y≠0 ∨ z≠0)
    (he : MvPolynomial.eval ![x,y,z] (tailPlane beta)=0) :
    ¬(MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 (tailPlane beta))=0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 (tailPlane beta))=0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 (tailPlane beta))=0) := by
  rintro ⟨hx,hy,hzder⟩
  have hd := tail_plane_partials beta x y z
  rw [hd.1] at hx
  rw [hd.2.1] at hy
  rw [hd.2.2] at hzder
  rw [tail_plane_eval] at he
  have hy0 : y=0 := (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hy).resolve_left h3)
  subst y
  by_cases hz : z=0
  · subst z
    have hx0 : x=0 := by
      have hh : beta*x^2=0 := by simpa using hzder
      exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hh).resolve_left hb)
    exact hp.elim (fun h=>h hx0) (fun h=>h.elim (fun h=>h rfl) (fun h=>h rfl))
  · have hx0 : x=0 := by
      have hneg : -(2:k)*beta≠0 := mul_ne_zero (neg_ne_zero.mpr h2) hb
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hz)).resolve_left hneg
    rw [hx0] at he
    have hh : beta*z^3=0 := by simpa using he
    exact mul_ne_zero hb (pow_ne_zero _ hz) hh

end ArithCoh.Parshin.PicardXLD
