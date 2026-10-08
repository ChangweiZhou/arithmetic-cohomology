import RequestProject.Parshin.CyclicQuartic.Geometry

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationEleven
open ArithCoh.Parshin.CyclicQuartic

/-- The order-four action preserves the actual affine equation. -/
theorem sigma_equation (z x w : ℂ) :
    equation z x (Complex.I*w)=equation z x w := by
  unfold equation
  have hi : Complex.I^4=1 := by
    calc Complex.I^4=(Complex.I^2)^2 := by ring
         _=1 := by rw [Complex.I_sq]; norm_num
  rw [mul_pow, hi, one_mul]

/-- Its action on the normalization coordinate is the sign involution. -/
theorem sigma_normalization (x w : ℂ) :
    (Complex.I*w)^2/x= -(w^2/x) := by
  simp [mul_pow, Complex.I_sq, neg_div]

theorem sigma_normalized_equation {q w : ℂ} (h : 4*w^2=q^3-q) :
    4*(Complex.I*w)^2=(-q)^3-(-q) := by
  simp only [mul_pow, Complex.I_sq]
  linear_combination -h

/-- The two named attachment coordinates are exchanged; extension to the
glued stable family is not asserted by this coordinate calculation. -/
theorem attachment_exchange : -(1:ℂ)= -1 ∧ -(-1:ℂ)=1 := by
  norm_num

/-- The tail's infinity label changes sign under the same action. -/
theorem sigma_tail_label (xi eta : ℂ) :
    xi/(Complex.I*eta)^2= -(xi/eta^2) := by
  simp [mul_pow, Complex.I_sq, div_neg]

end ArithCoh.Parshin.IterationEleven
