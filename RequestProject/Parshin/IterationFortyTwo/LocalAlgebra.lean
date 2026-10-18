import Mathlib.Tactic

/-! Exact equations and tangent-cone tests. These do not construct stable models. -/
namespace ArithCoh.Parshin.IterationFortyTwo

def symmetric {A : Type*} [CommRing A] (t x y z : A) : A :=
  x*y*z*(x+y+z) + t*(x^4+y^4+2*z^4)
def quotientEquation {A : Type*} [CommRing A] (t u w : A) : A :=
  2*(u^2-w)*(u+1)+t*(u^4+6*u^2*w+w^2+16)
def moving {A : Type*} [CommRing A] (t u : A) : A :=
  -8*t^2*u^4+8*t*u^3+(8*t-1)*u^2-2*u-1+16*t^2
def fixed {A : Type*} [CommRing A] (t u : A) : A :=
  2*u^2*(u+1)+t*(u^4+16)
def fixedD {A : Type*} [CommRing A] (t u : A) : A :=
  6*u^2+4*u+4*t*u^3
def fixedDD {A : Type*} [CommRing A] (t u : A) : A :=
  12*u+4+12*t*u^2
def movingD {A : Type*} [CommRing A] (t u : A) : A :=
  -32*t^2*u^3+24*t*u^2+2*(8*t-1)*u-2
def movingDD {A : Type*} [CommRing A] (t u : A) : A :=
  -96*t^2*u^2+48*t*u+2*(8*t-1)
def movingDDD {A : Type*} [CommRing A] (t u : A) : A :=
  -192*t^2*u+48*t

theorem coordinate_identity {A : Type*} [CommRing A] (t x y : A) :
    quotientEquation t (x+y) ((x-y)^2) = 8*symmetric t x y 1 := by
  unfold quotientEquation symmetric; ring

/-- Clearing denominators keeps this identity valid even in exceptional characteristic. -/
theorem completed_square {A : Type*} [CommRing A] (t u w : A) :
    t*quotientEquation t u w = (t*w-(u+1)+3*t*u^2)^2+moving t u := by
  unfold quotientEquation moving; ring

theorem moving_fibre {A : Type*} [CommRing A] (t u w : A)
    (hw : t*w=u+1-3*t*u^2) :
    t*quotientEquation t u w = moving t u := by
  rw [completed_square, hw]; ring

/-- Distinct square roots give distinct points; no node-count premise is used. -/
theorem exchanged_points_distinct {A : Type*} [Field A] (v : A)
    (h2 : (2:A) ≠ 0) (hv : v ≠ 0) : v ≠ -v := by
  intro h
  have : (2:A)*v=0 := by linear_combination h
  exact (mul_ne_zero h2 hv) this

/-- The actual Hessian determinant in (u,v) at a moving critical point. -/
def movingHessian {A : Type*} [CommRing A] (t u v : A) : A :=
  (12*u+4+12*t*u^2+12*t*v^2)*(8*t*v^2) - ((-4+24*t*u)*v)^2

theorem moving_hessian_identity {A : Type*} [CommRing A] (t u v : A)
    (hw : t*v^2=u+1-3*t*u^2) :
    movingHessian t u v = 8*v^2*movingDD t u := by
  unfold movingHessian movingDD
  linear_combination 96*t*v^2*hw

theorem moving_hessian_nonzero {A : Type*} [Field A] (t u v : A)
    (hw : t*v^2=u+1-3*t*u^2) (h8 : (8:A) ≠ 0)
    (hv : v ≠ 0) (hd : movingDD t u ≠ 0) : movingHessian t u v ≠ 0 := by
  rw [moving_hessian_identity t u v hw]
  exact mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hv)) hd

/-- Fixed-locus tangent determinant: u direction times the v direction. -/
def fixedHessian {A : Type*} [CommRing A] (t u : A) : A :=
  fixedDD t u * (2*(-2*(u+1)+6*t*u^2))

/-- Exact Taylor coefficients identify the derivative certificates with the equation. -/
theorem moving_taylor {A : Type*} [CommRing A] (t u h : A) :
    2*(moving t (u+h)-moving t u-movingD t u*h) =
      movingDD t u*h^2+(-64*t^2*u+16*t)*h^3-16*t^2*h^4 := by
  unfold moving movingD movingDD; ring

theorem fixed_taylor {A : Type*} [CommRing A] (t u h : A) :
    2*(fixed t (u+h)-fixed t u-fixedD t u*h) =
      fixedDD t u*h^2+(4+8*t*u)*h^3+2*t*h^4 := by
  unfold fixed fixedD fixedDD; ring

def affineDU {A : Type*} [CommRing A] (t u v : A) : A :=
  6*u^2+4*u-2*v^2+t*(4*u^3+12*u*v^2)
def affineDV {A : Type*} [CommRing A] (t u v : A) : A :=
  2*v*(-2*(u+1)+6*t*u^2+2*t*v^2)

theorem moving_gradient {A : Type*} [CommRing A] (t u v : A)
    (hw : t*v^2=u+1-3*t*u^2) :
    t*affineDU t u v=movingD t u ∧ affineDV t u v=0 := by
  constructor
  · unfold affineDU movingD; linear_combination (-2+12*t*u)*hw
  · unfold affineDV; linear_combination 4*v*hw

/-- Actual vanishing equation and gradient follow from the one-variable certificate. -/
theorem moving_critical_point {A : Type*} [Field A] (t u v : A)
    (ht : t ≠ 0) (hw : t*v^2=u+1-3*t*u^2)
    (hr : moving t u=0) (hd : movingD t u=0) :
    quotientEquation t u (v^2)=0 ∧ affineDU t u v=0 ∧ affineDV t u v=0 := by
  have he := moving_fibre t u (v^2) hw
  have hg := moving_gradient t u v hw
  rw [hr] at he
  rw [hd] at hg
  exact ⟨(mul_eq_zero.mp he).resolve_left ht,
    (mul_eq_zero.mp hg.1).resolve_left ht, hg.2⟩

end ArithCoh.Parshin.IterationFortyTwo
