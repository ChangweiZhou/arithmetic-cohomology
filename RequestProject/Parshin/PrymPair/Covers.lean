module
public import RequestProject.Parshin.PrymPair.Determinant
set_option autoImplicit false
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.PrymPair
variable {R : Type*} [CommRing R]

def poly4 (v : Fin 5 → R) : R[X] := C (v 0)+C (v 1)*X+C (v 2)*X^2+C (v 3)*X^3+C (v 4)*X^4

theorem quartic_column (a : R) (r : Fin 3 → R) :
    poly4 (quartic a r)=(X-C a)*(C (r 0)+C (r 1)*X+C (r 2)*X^2+X^3) := by
  change C (-a*r 0)+C (r 0-a*r 1)*X+C (r 1-a*r 2)*X^2+C (r 2-a)*X^3+C 1*X^4=_
  simp only [map_sub,map_neg,map_mul,map_one]
  ring

theorem q_columns (a b : R) :
    poly4 ![a*b,-(a+b),1,0,0]=(X-C a)*(X-C b) ∧
    poly4 ![0,a*b,-(a+b),1,0]=X*((X-C a)*(X-C b)) ∧
    poly4 ![0,0,a*b,-(a+b),1]=X^2*((X-C a)*(X-C b)) := by
  change C (a*b)+C (-(a+b))*X+C 1*X^2+C 0*X^3+C 0*X^4=_ ∧
    C 0+C (a*b)*X+C (-(a+b))*X^2+C 1*X^3+C 0*X^4=_ ∧
    C 0+C 0*X+C (a*b)*X^2+C (-(a+b))*X^3+C 1*X^4=_
  simp only [map_mul,map_neg,map_add,map_zero,map_one]
  constructor
  · ring
  · constructor <;> ring

theorem roots_cubic_polynomial (a b c : R) :
    C ((rootsCubic a b c) 0)+C ((rootsCubic a b c) 1)*X+
      C ((rootsCubic a b c) 2)*X^2+X^3=(X-C a)*(X-C b)*(X-C c) := by
  change C (-a*b*c)+C (a*b+a*c+b*c)*X+C (-(a+b+c))*X^2+X^3=_
  simp only [map_mul,map_neg,map_add]
  ring

theorem unsplit_quartic_column (a b p0 p1 : R) :
    poly4 ![a*b*p0,-(a+b)*p0+a*b*p1,p0-(a+b)*p1+a*b,p1-a-b,1]=
      (X-C a)*(X-C b)*(C p0+C p1*X+X^2) := by
  change C (a*b*p0)+C (-(a+b)*p0+a*b*p1)*X+C (p0-(a+b)*p1+a*b)*X^2+
    C (p1-a-b)*X^3+C 1*X^4=_
  simp only [map_mul,map_neg,map_add,map_sub,map_one]
  ring

theorem two_torsion_divisor {D : Type*} [AddCommGroup D]
    (branch infinity principal : D) (h : principal=2 • branch-2 • infinity) :
    2 • (branch-infinity)=principal := by rw [h]; abel

theorem complementary_classes {D L : Type*} [AddCommGroup D] [AddCommGroup L]
    (classOf : D →+ L) (S T ydiv infinity : D)
    (hy : ydiv=S+T-4 • infinity) (hprincipal : classOf ydiv=0)
    (htorsion : 2 • classOf (S-2 • infinity)=0) :
    classOf (S-2 • infinity)=classOf (T-2 • infinity) := by
  have hh : classOf (S-2 • infinity)+classOf (T-2 • infinity)=0 := by
    rw [← map_add]
    have he : S-2 • infinity+(T-2 • infinity)=ydiv := by rw [hy]; abel
    rw [he,hprincipal]
  rw [two_nsmul] at htorsion
  exact add_left_cancel (htorsion.trans hh.symm)
end ArithCoh.Parshin.PrymPair
