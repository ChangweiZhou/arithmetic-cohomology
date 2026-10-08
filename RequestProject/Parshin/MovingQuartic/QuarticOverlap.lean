import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Actual affine quartic overlap

The substitution `y=h*v` with `k=h⁻¹` induces an isomorphism of the actual
hypersurface coordinate rings over any commutative base on which `h` is a
unit. This is more than equality of two numerical transition matrices.
It is the `Z=1` overlap only: global projective gluing, residue/dualizing
identification and Hodge direct images are not constructed here.
-/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
variable {R : Type*} [CommRing R]
abbrev Plane (R : Type*) [CommRing R] := Polynomial (Polynomial R)

def quartic (k c : R) : Plane R :=
  C (C (k^2))*C (X^2)*(C (X^2)-2*X) -
    (X^4 + X^3*C X + 2*X*C X + C (X^4+X^3+3*X+1) + C (C c)*X^2)

def infinityQuartic (h c : R) : Plane R :=
  X^4 + C (C c)*X^2 + 1 + 2*X*C (X^2) +
    C (C h)*C X*(X^3+2*X+3) - C (C (h^2))*C (X^4) +
    C (C (h^3))*C (X^3) + C (C (h^4))*C (X^4)

/-- Evaluation of the actual finite-plane equation. -/
theorem quartic_eval (k c x y : R) :
    (quartic k c).eval₂ (evalRingHom y) x =
      k^2*y^2*(y^2-2*x) -
        (x^4+x^3*y+2*x*y+y^4+y^3+3*y+1+c*x^2) := by
  simp only [quartic, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_C, eval₂_X, eval₂_ofNat, eval₂_one, coe_evalRingHom,
    eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_ofNat, eval_one]
  ring

/-- Elimination from the original moving double-plane equations. The
incidence relation is substituted; no resultant or genericity is assumed. -/
theorem moving_incidence_iff (k c x y w : R) (hw : w=k*(x-y^2)) :
    w^2 = x^4+x^3*y+2*x*y+y^4+y^3+3*y+1+(k^2+c)*x^2 ↔
      (quartic k c).eval₂ (evalRingHom y) x = 0 := by
  rw [hw, quartic_eval, ← sub_eq_zero]
  have he : (k*(x-y^2))^2-
      (x^4+x^3*y+2*x*y+y^4+y^3+3*y+1+(k^2+c)*x^2) =
      k^2*y^2*(y^2-2*x)-(x^4+x^3*y+2*x*y+y^4+y^3+3*y+1+c*x^2) := by ring
  rw [he]

def rescaleY (h : Rˣ) : Polynomial R ≃ₐ[R] Polynomial R :=
  algEquivOfCompEqX (C (h : R)*X) (C ((h⁻¹ : Rˣ) : R)*X)
    (by simp only [mul_comp, C_comp, X_comp]; rw [← mul_assoc, ← C_mul]; simp)
    (by simp only [mul_comp, C_comp, X_comp]; rw [← mul_assoc, ← C_mul]; simp)

@[simp] theorem rescaleY_X (h : Rˣ) : rescaleY h X = C (h : R)*X := by
  simp [rescaleY]

@[simp] theorem rescaleY_C (h : Rˣ) (r : R) : rescaleY h (C r) = C r := by
  simp [rescaleY]

def planeRescale (h : Rˣ) : Plane R ≃+* Plane R :=
  Polynomial.mapEquiv (rescaleY h).toRingEquiv

@[simp] theorem planeRescale_X (h : Rˣ) : planeRescale h X = X := by
  simp [planeRescale, Polynomial.mapEquiv]

@[simp] theorem planeRescale_C (h : Rˣ) (p : Polynomial R) :
    planeRescale h (C p) = C (rescaleY h p) := by
  simp [planeRescale, Polynomial.mapEquiv]

theorem overlap_equation (h : Rˣ) (c : R) :
    planeRescale h (quartic ((h⁻¹ : Rˣ) : R) c) =
      -infinityQuartic (h : R) c := by
  simp only [quartic, infinityQuartic, map_sub, map_add, map_mul, map_pow,
    map_ofNat, map_one, planeRescale_X, planeRescale_C, rescaleY_X, rescaleY_C]
  try simp only [C_add, C_mul, C_pow, C_sub, C_ofNat, C_1]
  have hu2 : ((h⁻¹ : Rˣ) : R)^2*(h : R)^2 = 1 := by
    rw [← mul_pow, h.inv_mul, one_pow]
  have hu' : C (C (((h⁻¹ : Rˣ) : R)^2*(h : R)^2)) = (1 : Plane R) := by
    rw [hu2]; simp
  simp only [C_mul, C_pow] at hu'
  linear_combination (C (C (h : R))^2*C X^4-2*X*C X^2)*hu'

def finiteIdeal (h : Rˣ) (c : R) : Ideal (Plane R) :=
  Ideal.span {quartic ((h⁻¹ : Rˣ) : R) c}

def infinityIdeal (h : Rˣ) (c : R) : Ideal (Plane R) :=
  Ideal.span {infinityQuartic (h : R) c}

theorem overlap_ideal (h : Rˣ) (c : R) :
    infinityIdeal h c = (finiteIdeal h c).map (planeRescale h).toRingHom := by
  rw [finiteIdeal, Ideal.map_span, Set.image_singleton]
  change infinityIdeal h c = Ideal.span {planeRescale h (quartic _ c)}
  rw [overlap_equation, Ideal.span_singleton_neg]
  rfl

/-- Isomorphism of the actual quartic coordinate rings on the invertible
parameter overlap; neither ring is assumed to have any desired geometry. -/
def quarticOverlap (h : Rˣ) (c : R) :
    Plane R ⧸ finiteIdeal h c ≃+* Plane R ⧸ infinityIdeal h c :=
  Ideal.quotientEquiv _ _ (planeRescale h) (overlap_ideal h c)

theorem quarticOverlap_mk (h : Rˣ) (c : R) (p : Plane R) :
    quarticOverlap h c (Ideal.Quotient.mk (finiteIdeal h c) p) =
      Ideal.Quotient.mk (infinityIdeal h c) (planeRescale h p) := rfl
end ArithCoh.Parshin.MovingQuartic
