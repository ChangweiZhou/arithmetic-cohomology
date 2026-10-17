import RequestProject.Parshin.DepthTwoPacket.Cusp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Cusp
variable {R : Type*} [Field R] [CharZero R]
def I (beta : R) : R := (c beta)^2-3*b*d beta
def J (beta : R) : R := 9*b*c beta*d beta-27*a beta*(d beta)^2-2*(c beta)^3

theorem a_ne_zero (beta : R) (h : beta^2-2*beta-2=0) : a beta ≠ 0 := by
  intro he
  have hb : beta=0 := by simpa [a] using he
  rw [hb] at h
  norm_num at h

theorem d_ne_zero (beta : R) (h : beta^2-2*beta-2=0) : d beta ≠ 0 := by
  have hb : (3:R)-beta ≠ 0 := by
    intro he
    have hh : beta=3 := (sub_eq_zero.mp he).symm
    rw [hh] at h
    norm_num at h
  exact mul_ne_zero (by norm_num) hb

theorem j1728_value (beta : R) (h : beta^2-2*beta-2=0) :
    256*(b^2-3*a beta*c beta)^3/((a beta)^2*disc beta)=1728 := by
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero 2 (a_ne_zero beta h)) (disc_ne_zero beta h))).mpr
  simpa only [mul_assoc] using j1728_identity beta h
theorem J_square_inverse (beta : R) (h : beta^2-2*beta-2=0) :
    (J beta)^2*((10935/512:R)*beta+(8019/512:R))=1 := by
  simp only [J,a,b,c,d]
  linear_combination ((135/2:R)*beta^5+(-981/2:R)*beta^4+(2043/2:R)*beta^3+(-261/2:R)*beta^2+(-1851/2:R)*beta+(-549/2:R))*h
theorem quartic_discriminant_ne_zero (beta : R) (h : beta^2-2*beta-2=0) :
    4*(I beta)^3-(J beta)^2 ≠ 0 := by
  have hi : I beta=0 := j0_invariant beta h
  intro he
  have hh := J_square_inverse beta h
  rw [hi] at he
  have hz : (J beta)^2=0 := by linear_combination -he
  rw [hz] at hh
  norm_num at hh

theorem j0_value (beta : R) (h : beta^2-2*beta-2=0) :
    6912*(I beta)^3/(4*(I beta)^3-(J beta)^2)=0 := by
  have hi : I beta=0 := j0_invariant beta h
  rw [hi]
  simp
end ArithCoh.Parshin.DepthTwoPacket.Cusp
