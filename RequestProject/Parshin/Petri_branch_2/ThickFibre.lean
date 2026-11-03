import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.Petri_branch_2
variable {R : Type*} [CommRing R]

def quarticFamily (a x y z : R) : R :=
  (a+1)*(x*z-y^2)^2+a*(x^4+y^4+z^4)

/-- Integral form of the K4 factorization; no division by three is required. -/
theorem special_factorization (a i x y z : R) (ha : 3*a+1=0) (hi : i^2=-1) :
    3*quarticFamily a x y z =
      -(x-y+z)*(x+y+z)*(x-z+i*y)*(x-z-i*y) := by
  unfold quarticFamily
  linear_combination ((x*z-y^2)^2+x^4+y^4+z^4)*ha -
    y^2*((x+z)^2-y^2)*hi

/-- The parameter direction is transverse on the special equation. -/
theorem parameter_transverse (x y z : R)
    (h : 2*(x*z-y^2)^2-(x^4+y^4+z^4)=0) :
    (x*z-y^2)^2+(x^4+y^4+z^4)=3*(x*z-y^2)^2 := by
  linear_combination -h

theorem affine_equation (a x y : R) :
    quarticFamily a x y 1 =
      (2*a+1)*y^4-2*(a+1)*x*y^2+(a+1)*x^2+a*(x^4+1) := by
  unfold quarticFamily; ring

theorem special_affine (a x y : R) (ha : 3*a+1=0) :
    3*quarticFamily a x y 1 = y^4-4*x*y^2-(x^2-1)^2 := by
  unfold quarticFamily
  linear_combination ((x-y^2)^2+x^4+y^4+1)*ha

theorem projection_centre (a : R) : quarticFamily a 0 1 0=2*a+1 := by
  unfold quarticFamily; ring

theorem centre_special_unit_certificate (a : R) (ha : 3*a+1=0) :
    3*(2*a+1)=1 := by linear_combination 2*ha

/-- Six explicit pairwise line intersections, with their squared Q values. -/
theorem six_node_Q_values (i : R) (hi : i^2=-1) :
    ((-1:R)-0^2)^2=1 ∧
    (-i-(1-i)^2)^2=-1 ∧ (i-(1+i)^2)^2=-1 ∧
    (i-(-1-i)^2)^2=-1 ∧ (-i-(-1+i)^2)^2=-1 ∧
    ((1:R)-0^2)^2=1 := by
  constructor
  · ring
  constructor
  · linear_combination (i^2-2*i+2)*hi
  constructor
  · linear_combination (i^2+2*i+2)*hi
  constructor
  · linear_combination (i^2+2*i+2)*hi
  constructor
  · linear_combination (i^2-2*i+2)*hi
  · ring

end ArithCoh.Parshin.Petri_branch_2
