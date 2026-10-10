import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLE
variable {k : Type*} [Field k]

def specialPlane : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1^3*MvPolynomial.X 2+
    MvPolynomial.X 1*MvPolynomial.X 2^3-MvPolynomial.X 0^4

lemma special_plane_eval (x w t : k) :
    MvPolynomial.eval ![x,w,t] specialPlane=w^3*t+w*t^3-x^4 := by
  simp [specialPlane]

lemma special_plane_partials (h3 : (3:k)=0) (x w t : k) :
    MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 0 specialPlane)=-x^3 ∧
    MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 1 specialPlane)=t^3 ∧
    MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 2 specialPlane)=w^3 := by
  have h4 : (4:k)=1 := by linear_combination h3
  simp [specialPlane,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X,h3,h4]

/-- Pointwise projective Jacobian nonvanishing over every characteristic-three
field, including every field extension. A smooth scheme is not postulated. -/
theorem special_projective_jacobian (h3 : (3:k)=0) (x w t : k)
    (hp : x≠0 ∨ w≠0 ∨ t≠0) :
    ¬(MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 0 specialPlane)=0 ∧
      MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 1 specialPlane)=0 ∧
      MvPolynomial.eval ![x,w,t] (MvPolynomial.pderiv 2 specialPlane)=0) := by
  rintro ⟨hx,hw,ht⟩
  have hd := special_plane_partials h3 x w t
  rw [hd.1] at hx
  rw [hd.2.1] at hw
  rw [hd.2.2] at ht
  have hx0 : x=0 := (pow_eq_zero_iff (by decide)).mp (neg_eq_zero.mp hx)
  have hw0 : w=0 := (pow_eq_zero_iff (by decide)).mp ht
  have ht0 : t=0 := (pow_eq_zero_iff (by decide)).mp hw
  exact hp.elim (fun h=>h hx0) (fun h=>h.elim (fun h=>h hw0) (fun h=>h ht0))

end ArithCoh.Parshin.PicardXLE
