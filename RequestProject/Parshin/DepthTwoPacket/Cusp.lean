import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Cusp
variable {R : Type*} [Field R] [CharZero R]
def a (beta : R) : R := 8*beta
def b : R := 4
def c (beta : R) : R := (2/3)*(beta-2)
def d (beta : R) : R := (2/27)*(3-beta)
def sextic (beta x : R) : R := a beta*x^6+b*x^4+c beta*x^2+d beta
def deriv (beta x : R) : R := 6*a beta*x^5+4*b*x^3+2*c beta*x
def disc (beta : R) : R := b^2*(c beta)^2-4*a beta*(c beta)^3-4*b^3*d beta-27*(a beta)^2*(d beta)^2+18*a beta*b*c beta*d beta
theorem smooth_certificate (beta x : R) (h : beta^2-2*beta-2=0) :
  ((5832:R)*beta*x^4+(243:R)*beta*x^2+(27/2:R)*beta+(4374:R)*x^4+(162:R)*x^2+(27/2:R))*sextic beta x+((-972:R)*beta*x^5+(-405/4:R)*beta*x^3+(-45/4:R)*beta*x+(-729:R)*x^5+(-135/2:R)*x^3+(-45/4:R)*x)*deriv beta x=1 := by
  unfold sextic deriv a b c d
  linear_combination ((-2916:R)*x^8+(2160:R)*x^6+(-405:R)*x^4+(-24:R)*x^2+(-1:R))*h

theorem no_multiple_affine_root (beta x : R) (h : beta^2-2*beta-2=0)
    (hf : sextic beta x=0) : deriv beta x ≠ 0 := by
  intro hd
  have he := smooth_certificate beta x h
  rw [hf,hd] at he
  norm_num at he

theorem j1728_identity (beta : R) (h : beta^2-2*beta-2=0) :
    256*(b^2-3*a beta*c beta)^3=1728*(a beta)^2*disc beta := by
  simp only [disc,a,b,c,d]
  linear_combination ((1048576:R)*beta^4+(-1048576:R)*beta^3+(-3932160:R)*beta^2+(-2621440:R)*beta+(-524288:R))*h
theorem disc_inverse (beta : R) (h : beta^2-2*beta-2=0) :
    disc beta*((-27/128:R)*beta+(-27/128:R))=1 := by
  unfold disc a b c d
  linear_combination ((4:R)*beta^3+(-6:R)*beta^2+(-23/2:R)*beta+(-5/2:R))*h

theorem disc_ne_zero (beta : R) (h : beta^2-2*beta-2=0) : disc beta ≠ 0 := by
  intro he
  have hi := disc_inverse beta h
  rw [he] at hi
  norm_num at hi
theorem j0_invariant (beta : R) (h : beta^2-2*beta-2=0) : (c beta)^2-3*b*d beta=0 := by
  unfold c b d
  linear_combination ((4/9:R))*h
end ArithCoh.Parshin.DepthTwoPacket.Cusp
