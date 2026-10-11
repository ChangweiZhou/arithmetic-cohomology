import RequestProject.Parshin.PetriTraceDuality.QuarticAlgebra
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
variable {R : Type*} [CommRing R]

def family (A X Y Z : R) : R := (A+1)*(X*Z-Y^2)^2+A*(X^4+Y^4+Z^4)

theorem root_powers (r : R) (hr : r^2-r+1=0) :
    r^2=r-1 ∧ r^3=-1 ∧ r^4=-r ∧ r^5=1-r := by
  refine ⟨by linear_combination hr,?_,?_,?_⟩
  · linear_combination (r+1)*hr
  · linear_combination (r^2+r)*hr
  · linear_combination (r^3+r^2-1)*hr

def rootUnit (r : R) (hr : r^2-r+1=0) : Rˣ where
  val := r
  inv := 1-r
  val_inv := by linear_combination -hr
  inv_val := by linear_combination -hr

theorem centre_value (A r : R) (hr : r^2-r+1=0) : family A r 0 1=r^2 := by
  have hh := root_powers r hr
  simp only [family,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
    one_pow,mul_one,sub_zero,add_zero,hh.2.2.1]
  linear_combination A*hr

theorem centre_unit (A r : R) (hr : r^2-r+1=0) : IsUnit (family A r 0 1) := by
  rw [centre_value A r hr]
  exact (rootUnit r hr).isUnit.pow 2

def coefficients (A r c b : R) : Fin 4→R :=
  ![-r*(b^4+A*(c^4+2*b^4)),
    -r*(-2*c*b^2+A*(4*c^3*r-2*c*b^2)),
    -r*(c^2-2*r*b^2+A*(c^2*(6*r-5)-2*r*b^2)),
    -r*(2*c*r+2*A*c*(r-2))]

/-- Both projection charts are covered, with arbitrary T=c and Y=b.
Multiplication by the unit r² clears the monic equation without localization. -/
theorem chart_identity (A r c b z : R) (hr : r^2-r+1=0) :
    family A (c+r*z) b z=r^2*(z^4+coefficients A r c b 3*z^3+
      coefficients A r c b 2*z^2+coefficients A r c b 1*z+coefficients A r c b 0) := by
  obtain ⟨h2,h3,h4,h5⟩ := root_powers r hr
  change family A (c+r*z) b z=r^2*(z^4+
    (-r*(2*c*r+2*A*c*(r-2)))*z^3+
    (-r*(c^2-2*r*b^2+A*(c^2*(6*r-5)-2*r*b^2)))*z^2+
    (-r*(-2*c*b^2+A*(4*c^3*r-2*c*b^2)))*z+
    (-r*(b^4+A*(c^4+2*b^4))))
  unfold family
  ring_nf
  simp only [h2,h3,h4,h5]
  ring

open Polynomial
abbrev QuadraticRing := AdjoinRoot (X^2-X+1 : ℤ[X])
def rho : QuadraticRing := AdjoinRoot.root (X^2-X+1 : ℤ[X])
theorem rho_relation : rho^2-rho+1=0 := by
  have h := AdjoinRoot.eval₂_root (X^2-X+1 : ℤ[X])
  rw [eval₂_add,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one] at h
  exact h
/-- Concrete universal arithmetic base, not a structure asserting the result. -/
abbrev ArithmeticBase := Polynomial QuadraticRing
def universalRho : ArithmeticBase := C rho
theorem universal_relation : universalRho^2-universalRho+1=0 := by
  simpa [universalRho] using congrArg (C : QuadraticRing→+*ArithmeticBase) rho_relation

theorem universal_centre_unit : IsUnit (family (X:ArithmeticBase) universalRho 0 1) :=
  centre_unit X universalRho universal_relation
end ArithCoh.Parshin.UnitCentre
