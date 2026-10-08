import RequestProject.Parshin.MovingQuartic.QuarticOverlap
import RequestProject.Parshin.MovingQuartic.TriangularCertificate
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Complete central affine singularity test

Derivatives are taken from the actual quartic polynomial. The classification
covers all points of the `Z=1` central chart over a characteristic-zero field,
not a list of sampled points. Nonzero Hessian determinants are proved here;
the geometric ordinary-node theorem and smoothing orders are not supplied.
-/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def centralXSlice (c v : K) : Polynomial K :=
  X^4 + C c*X^2 + 1 + C (2*v^2)*X

def centralYSlice (c x : K) : Polynomial K :=
  C (x^4+c*x^2+1) + C (2*x)*X^2

theorem central_slice (c v : K) :
    row (infinityQuartic (0 : K) c) v = centralXSlice c v := by
  simp [row, infinityQuartic, centralXSlice, C_ofNat] <;> ring

theorem centralX_value (c x v : K) :
    (centralXSlice c v).eval x = x^4+c*x^2+1+2*x*v^2 := by
  simp [centralXSlice]; ring

theorem centralX_derivative (c x v : K) :
    (centralXSlice c v).derivative.eval x = 4*x^3+2*c*x+2*v^2 := by
  simp [centralXSlice, derivative_mul, derivative_pow] <;> ring

theorem centralY_value (c x v : K) :
    (centralYSlice c x).eval v = x^4+c*x^2+1+2*x*v^2 := by
  simp [centralYSlice]

theorem centralY_derivative (c x v : K) :
    (centralYSlice c x).derivative.eval v = 4*x*v := by
  simp [centralYSlice, derivative_mul, derivative_pow] <;> ring

def centralAffineSingular (c x v : K) : Prop :=
  (centralXSlice c v).eval x = 0 ∧
  (centralXSlice c v).derivative.eval x = 0 ∧
  (centralYSlice c x).derivative.eval v = 0

theorem centralAffineSingular_iff (c x v : K) :
    centralAffineSingular c x v ↔
      v=0 ∧ ((x^2=1 ∧ c= -2) ∨ (x^2= -1 ∧ c=2)) := by
  rw [centralAffineSingular, centralX_value, centralX_derivative, centralY_derivative]
  constructor
  · rintro ⟨h0,hx,hv⟩
    have hx0 : x ≠ 0 := by
      intro h; subst x; norm_num at h0
    have hv0 : v=0 := by
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (by norm_num) hx0)
    subst v
    simp only [zero_pow (by decide : 2≠0), mul_zero, add_zero] at h0 hx
    have hfactor : (2*x)*(2*x^2+c)=0 := by
      linear_combination hx
    have hc : 2*x^2+c=0 :=
      (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero (by norm_num) hx0)
    have hs : (x^2-1)*(x^2+1)=0 := by
      linear_combination x^2*hc-h0
    refine ⟨rfl,?_⟩
    rcases mul_eq_zero.mp hs with hs | hs
    · left
      have hxs : x^2=1 := sub_eq_zero.mp hs
      refine ⟨hxs,?_⟩
      rw [hxs] at hc
      linear_combination hc
    · right
      have hxs : x^2= -1 := by linear_combination hs
      refine ⟨hxs,?_⟩
      rw [hxs] at hc
      linear_combination hc
  · rintro ⟨rfl, (⟨hs,rfl⟩ | ⟨hs,rfl⟩)⟩ <;>
      simp only [zero_pow (by decide : 2≠0), mul_zero, add_zero] <;>
      constructor
    · linear_combination (x^2-1)*hs
    · constructor
      · linear_combination 4*x*hs
      · exact True.intro
    · linear_combination (x^2+1)*hs
    · constructor
      · linear_combination 4*x*hs
      · exact True.intro

/-- No affine singularities for the generic central parameter. This does not
exclude the central node on the missing projective chart. -/
theorem central_generic_nonsingular {c : K} (hc : c≠2) (hc' : c≠ -2) (x v : K) :
    ¬ centralAffineSingular c x v := by
  rw [centralAffineSingular_iff]
  rintro ⟨_, (⟨_,h⟩ | ⟨_,h⟩)⟩
  · exact hc' h
  · exact hc h

def centralHessian (c x v : K) : K :=
  (centralXSlice c v).derivative.derivative.eval x *
    (centralYSlice c x).derivative.derivative.eval v - (4*v)^2

theorem central_two_Hessian {x : K} (hx : x^2= -1) :
    centralHessian 2 x 0 = -32*x ∧ centralHessian 2 x 0 ≠ 0 := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have h : centralHessian 2 x 0 = -32*x := by
    simp [centralHessian, centralXSlice, centralYSlice, derivative_mul, derivative_pow]
    linear_combination 48*x*hx
  refine ⟨h,?_⟩
  rw [h]
  exact mul_ne_zero (by norm_num) hx0
end ArithCoh.Parshin.MovingQuartic
