import RequestProject.Parshin.UnitCentre.Algebra
import Mathlib.Topology.Algebra.Polynomial
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
variable {K : Type*} [Field K] [CharZero K]

def limitFamily (X Y Z : K) : K := (X*Z-Y^2)^2+X^4+Y^4+Z^4

theorem centre_at_infinity (r : K) (hr : r^2-r+1=0) : limitFamily r 0 1=0 := by
  have hp := root_powers r hr
  simp only [limitFamily,mul_one,zero_pow (by decide : (2:ℕ)≠0),
    zero_pow (by decide : (4:ℕ)≠0),sub_zero,add_zero,one_pow,hp.2.2.1]
  linear_combination hr

theorem centre_partial (r : K) (hr : r^2-r+1=0) :
    2*r+4*r^3=2*(r-2) ∧ 2*(r-2)≠0 := by
  have hp := root_powers r hr
  constructor
  · rw [hp.2.1]; ring
  · have hn : r≠2 := by intro h; rw [h] at hr; norm_num at hr
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)

def scaled (r b u w : K) : K :=
  (r*w^2+u*w-u^2*b^2)^2+2*(r-2)*w^3+
    u*(6*r-5-2*r*b^2)*w^2+u^2*(4*r-2*b^2)*w+u^3*(1+2*b^4)

/-- Exact denominator-cleared degeneration, before any root-continuation theorem. -/
theorem scaled_family (r b u w : K) (hr : r^2-r+1=0) (hu : u≠0) :
    u^4*family u⁻¹ (1+r*w/u) b (w/u)=scaled r b u w := by
  obtain ⟨h2,h3,h4,h5⟩ := root_powers r hr
  unfold family scaled
  field_simp [hu]
  ring_nf
  simp only [h2,h3,h4,h5]
  ring

theorem scaled_limit (r b w : K) : scaled r b 0 w=w^3*(r^2*w+2*(r-2)) := by
  unfold scaled; ring

open Polynomial
def escapePolynomial (r : K) : K[X] := C (r^2)*X^4+C (2*(r-2))*X^3
def escapeRoot (r : K) : K := 2*r*(r-2)

/-- The nonzero root of the actual limiting polynomial is simple. This does
not assert the O(1) continuation of roots for the complex family. -/
theorem escape_simple (r : K) (hr : r^2-r+1=0) :
    escapeRoot r≠0 ∧ (escapePolynomial r).eval (escapeRoot r)=0 ∧
      (escapePolynomial r).derivative.eval (escapeRoot r)≠0 := by
  have h3 := (root_powers r hr).2.1
  have hpartial := (centre_partial r hr).2
  have hr0 : r≠0 := (rootUnit r hr).isUnit.ne_zero
  have hx : escapeRoot r≠0 := by
    unfold escapeRoot
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr0)
      (by intro h; exact hpartial (by rw [h,mul_zero]))
  have hw : r^2*escapeRoot r+2*(r-2)=0 := by
    unfold escapeRoot
    linear_combination 2*(r-2)*h3
  refine ⟨hx,?_,?_⟩
  · simp only [escapePolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination (escapeRoot r)^3*hw
  · have hd : (escapePolynomial r).derivative.eval (escapeRoot r)=r^2*(escapeRoot r)^3 := by
      simp [escapePolynomial,derivative_pow]
      linear_combination 3*(escapeRoot r)^2*hw
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ hr0) (pow_ne_zero _ hx)
end ArithCoh.Parshin.UnitCentre
