import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Frobenius
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Algebra in a commutative Frobenius field or integral order. Instantiating
this ring with the actual ordinary irreducible Prym endomorphism algebra is
the geometric/Tate input; a differential matrix is not such an input. -/
theorem frobenius_sum_square (F V p b : R) (hF : F ≠ 0) (hFV : F*V=p)
    (hpoly : F^4+b*F^2+p^2=0) : (F+V)^2=2*p-b := by
  have hmul : F^2*((F+V)^2-(2*p-b))=0 := by
    linear_combination hpoly+(F*V+p+2*F^2)*hFV
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hF))

theorem rm_identity_up_to_sign (F V p b d e : R) (hF : F ≠ 0) (hFV : F*V=p)
    (hpoly : F^4+b*F^2+p^2=0) (hscalar : 8*p-4*b=2*d^2) (hRM : e^2=2) :
    2*(F+V)=d*e ∨ 2*(F+V)= -(d*e) := by
  have hsum := frobenius_sum_square F V p b hF hFV hpoly
  have hsquare : (2*(F+V))^2=(d*e)^2 := by
    rw [mul_pow,mul_pow,hRM]
    linear_combination 4*hsum+hscalar
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp hsquare

/-- Distinguishing the two signs requires a faithful distinction of their
images AND the preceding up-to-sign algebraic identity. -/
theorem determine_sign {S : Type*} [AddGroup S] (a b : R) (image : R → S)
    (hopposite : image (-b)= -image b) (halgebra : a=b ∨ a= -b)
    (himage : image a=image b) (hseparate : image b ≠ -image b) : a=b := by
  rcases halgebra with h | h
  · exact h
  · exfalso
    rw [h,hopposite] at himage
    exact hseparate himage.symm
end ArithCoh.Parshin.MWDivisionFrobenius.Frobenius
