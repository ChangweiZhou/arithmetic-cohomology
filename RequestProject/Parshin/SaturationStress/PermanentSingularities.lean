import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.SaturationStress
structure Parameters (R : Type*) where
  a : R
  b : R
  c : R
  e : R
  zeta : R
  c1 : R
  c2 : R
  c3 : R
  d1 : R
  d2 : R
  d3 : R
variable {R : Type*} [CommRing R]
def q (p : Parameters R) (x y z : R) :=
  p.a*x^2+p.b*y^2+p.c*z^2+p.e*x*z+p.zeta*y*z
def g1 (p : Parameters R) (y z : R) :=
  p.b^2*y^4+2*p.b*p.zeta*y^3*z+p.c1*y^2*z^2+p.c2*y*z^3+p.c3*z^4
def g2 (p : Parameters R) (x z : R) :=
  p.a^2*x^4+2*p.a*p.e*x^3*z+p.d1*x^2*z^2+p.d2*x*z^3+p.d3*z^4
def family (p : Parameters R) (s x y z : R) :=
  s*(q p x y z)^2+(1-s)*(g1 p y z-s*g2 p x z)
def squarePart (p : Parameters R) (s x y z : R) :=
  s*p.a*x^2+p.b*y^2+s*p.e*x*z+p.zeta*y*z+s*p.c*z^2
def residual (p : Parameters R) (s x y z : R) :=
  s*(p.e^2+2*p.a*p.c-p.d1)*x^2+(p.c1-p.zeta^2)*y^2+
  s*(2*p.c*p.e-p.d2)*x*z+p.c2*y*z+(s*p.c^2+p.c3-s*p.d3)*z^2

theorem global_square_identity (p : Parameters R) (s x y z : R) :
    family p s x y z=(squarePart p s x y z)^2+(1-s)*z^2*residual p s x y z := by
  unfold family q g1 g2 squarePart residual
  ring

theorem infinity_equation (p : Parameters R) (s x y : R) :
    family p s x y 0=(s*p.a*x^2+p.b*y^2)^2 := by
  simp [family,q,g1,g2]
  ring

def liftParameters (p : Parameters R) : Parameters (Polynomial R) where
  a := Polynomial.C p.a
  b := Polynomial.C p.b
  c := Polynomial.C p.c
  e := Polynomial.C p.e
  zeta := Polynomial.C p.zeta
  c1 := Polynomial.C p.c1
  c2 := Polynomial.C p.c2
  c3 := Polynomial.C p.c3
  d1 := Polynomial.C p.d1
  d2 := Polynomial.C p.d2
  d3 := Polynomial.C p.d3
open Polynomial
-- Actual formal derivatives of the polynomial in each coordinate.
def dx (p : Parameters R) (s x y z : R) :=
  eval x (derivative (family (liftParameters p) (C s) X (C y) (C z)))
def dy (p : Parameters R) (s x y z : R) :=
  eval y (derivative (family (liftParameters p) (C s) (C x) X (C z)))
def dz (p : Parameters R) (s x y z : R) :=
  eval z (derivative (family (liftParameters p) (C s) (C x) (C y) X))

theorem infinity_dx (p : Parameters R) (s x y : R) :
    dx p s x y 0=4*s*p.a*x*(s*p.a*x^2+p.b*y^2) := by
  simp [dx,family,q,g1,g2,liftParameters,derivative_mul,derivative_pow]
  ring

theorem infinity_dy (p : Parameters R) (s x y : R) :
    dy p s x y 0=4*p.b*y*(s*p.a*x^2+p.b*y^2) := by
  simp [dy,family,q,g1,g2,liftParameters,derivative_mul,derivative_pow]
  ring

theorem infinity_dz (p : Parameters R) (s x y : R) :
    dz p s x y 0=2*(s*p.a*x^2+p.b*y^2)*(s*p.e*x+p.zeta*y) := by
  simp [dz,family,q,g1,g2,liftParameters,derivative_mul,derivative_pow]
  ring

theorem permanent_zero (p : Parameters R) (s x y : R)
    (h : s*p.a*x^2+p.b*y^2=0) :
    family p s x y 0=0 ∧ dx p s x y 0=0 ∧ dy p s x y 0=0 ∧ dz p s x y 0=0 := by
  simp [infinity_equation,infinity_dx,infinity_dy,infinity_dz,h]

/-- At every finite parameter there is a nonzero projective-coordinate
representative annihilating the equation and all actual formal partials. -/
theorem every_finite_parameter_singular {K : Type*} [Field K] [IsAlgClosed K]
    (p : Parameters K) (s : K) (hb : p.b ≠ 0) :
    ∃ y : K, family p s 1 y 0=0 ∧ dx p s 1 y 0=0 ∧
      dy p s 1 y 0=0 ∧ dz p s 1 y 0=0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-s*p.a/p.b) (by decide : 0<2)
  refine ⟨y,permanent_zero p s 1 y ?_⟩
  rw [hy]
  field_simp
  <;> ring
end ArithCoh.Parshin.SaturationStress
#print axioms ArithCoh.Parshin.SaturationStress.global_square_identity
#print axioms ArithCoh.Parshin.SaturationStress.infinity_equation
#print axioms ArithCoh.Parshin.SaturationStress.infinity_dx
#print axioms ArithCoh.Parshin.SaturationStress.infinity_dy
#print axioms ArithCoh.Parshin.SaturationStress.infinity_dz
#print axioms ArithCoh.Parshin.SaturationStress.permanent_zero
#print axioms ArithCoh.Parshin.SaturationStress.every_finite_parameter_singular
