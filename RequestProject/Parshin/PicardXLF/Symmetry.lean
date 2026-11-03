import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLF
variable {R : Type*} [CommRing R]

def scaledPlane (e x y z : R) : R := y^3*z-x^4-z^4-e*x*z^3

theorem sign_family (e x y z : R) :
    scaledPlane e (-x) y z=scaledPlane (-e) x y z := by
  unfold scaledPlane;ring

theorem rotation_family (e x y z : ℂ) :
    scaledPlane e (Complex.I*x) y z=scaledPlane (Complex.I*e) x y z := by
  have hi : Complex.I^4=1 := by norm_num [pow_succ,Complex.I_mul_I]
  simp only [scaledPlane,mul_pow,hi,one_mul]
  ring

def rotationFrame : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.I,-1,Complex.I]

theorem rotation_frame_det : rotationFrame.det=1 := by
  simp [rotationFrame,Matrix.det_fin_three,Matrix.diagonal,Matrix.cons_val_two]

noncomputable def limitPlane {K : Type*} [Field K] : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 1^3*MvPolynomial.X 2-MvPolynomial.X 0^4-MvPolynomial.X 2^4

lemma limit_plane_partials {K : Type*} [Field K] (x y z : K) :
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 limitPlane)=-4*x^3 ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 limitPlane)=3*y^2*z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 limitPlane)=y^3-4*z^3 := by
  simp [limitPlane,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X]
  ring

/-- Actual projective polynomial Jacobian of the smooth limiting curve.
A proper holomorphic family and its Hodge sheaf are not constructed here. -/
theorem limit_projective_jacobian {K : Type*} [Field K]
    (h3 : (3:K)≠0) (h4 : (4:K)≠0) (x y z : K)
    (hp : x≠0 ∨ y≠0 ∨ z≠0)
    (he : MvPolynomial.eval ![x,y,z] limitPlane=0) :
    ¬(MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 limitPlane)=0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 limitPlane)=0 ∧
      MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 limitPlane)=0) := by
  rintro ⟨hx,hy,hz⟩
  have hd := limit_plane_partials x y z
  rw [hd.1] at hx
  rw [hd.2.1] at hy
  rw [hd.2.2] at hz
  have hx0 : x=0 := (pow_eq_zero_iff (by decide)).mp
    ((mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr h4))
  subst x
  by_cases hz0 : z=0
  · subst z
    have hy3 : y^3=0 := by simpa using hz
    have hy0 : y=0 := (pow_eq_zero_iff (by decide : (3:ℕ)≠0)).mp hy3
    exact hp.elim (fun h=>h rfl) (fun h=>h.elim (fun h=>h hy0) (fun h=>h rfl))
  · have hy0 : y=0 := (pow_eq_zero_iff (by decide)).mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hz0)).resolve_left h3)
    have he0 : z^4=0 := by simpa [limitPlane,hy0] using he
    exact hz0 ((pow_eq_zero_iff (by decide)).mp he0)

end ArithCoh.Parshin.PicardXLF
