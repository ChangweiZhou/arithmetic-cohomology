import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.CyclicQuartic

/-- Actual tenth-round affine cyclic quartic. -/
def cubic (z x : ℂ) : ℂ := 4*x^3+(x+z)^2

def equation (z x w : ℂ) : ℂ := w^4-cubic z x

def cubicDerivative (z x : ℂ) : ℂ := 12*x^2+2*x+2*z

/-- The cubic discriminant formula is evaluated on the actual coefficients. -/
theorem cubic_discriminant (z : ℂ) :
    (1:ℂ)^2*(2*z)^2-4*4*(2*z)^3-4*(1:ℂ)^3*z^2-
      27*4^2*(z^2)^2+18*4*1*(2*z)*z^2 = 16*z^3*(1-27*z) := by ring

/-- All affine critical points are classified directly from the equation and
its derivatives; no discriminant-recognition assumption is needed. -/
theorem singular_iff (z x w : ℂ) :
    (equation z x w=0 ∧ cubicDerivative z x=0 ∧ 4*w^3=0) ↔
      (z=0 ∧ x=0 ∧ w=0) ∨ (z=1/27 ∧ x= -1/9 ∧ w=0) := by
  constructor
  · rintro ⟨hF,hx,hw⟩
    have hw0 : w=0 := by
      have hpow : w^3=0 := by linear_combination hw/4
      exact eq_zero_of_pow_eq_zero hpow
    subst w
    have hz : z= -6*x^2-x := by unfold cubicDerivative at hx; linear_combination hx/2
    have hfac : x^3*(9*x+1)=0 := by
      rw [hz] at hF
      unfold equation cubic at hF
      linear_combination -hF/4
    rcases mul_eq_zero.mp hfac with hx0 | hx1
    · have hx0 : x=0 := eq_zero_of_pow_eq_zero hx0
      left; subst x; norm_num at hz ⊢; exact hz
    · have hx0 : x= -1/9 := by linear_combination hx1/9
      right; rw [hx0] at hz
      norm_num at hz
      exact ⟨hz,hx0,rfl⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
      norm_num [equation,cubic,cubicDerivative]

/-- Exact central ramified chart. Cancelling r¹² requires r≠0; the polynomial
identity itself is valid even at r=0. No stable gluing is claimed. -/
theorem central_chart (r x w : ℂ) :
    equation (r^4) (-r^4+r^6*x) (r^3*w) = r^12*(w^4-x^2+4*(1-r^2*x)^3) := by
  unfold equation cubic; ring

/-- Exact second-cusp chart, including its leading tail equation. -/
theorem second_chart (r x w : ℂ) :
    equation (1/27+r^4) (-1/9+r^2*x) (r*w) =
      r^4*(w^4+x^2/3+4/27-r^2*(4*x^3+2*x)-r^4) := by
  unfold equation cubic; ring

/-- Potential-good-reduction chart is only a coordinate identity here. -/
theorem infinity_chart {r : ℂ} (hr : r≠0) (x w : ℂ) :
    r^12*equation (r⁻¹^6) (r⁻¹^4*x) (r⁻¹^3*w) = w^4-4*x^3-(1+r^2*x)^2 := by
  unfold equation cubic
  field_simp; ring

/-- On x≠0 the proposed normalization coordinates satisfy the actual elliptic
curve equation and recover x. -/
theorem normalization_forward {x w : ℂ} (hx : x≠0) (hF : equation 0 x w=0) :
    4*w^2=(w^2/x)^3-w^2/x ∧ x=((w^2/x)^2-1)/4 := by
  have h : w^4=x^2*(4*x+1) := by unfold equation cubic at hF; linear_combination hF
  constructor
  · field_simp
    linear_combination -w^2*h
  · field_simp
    linear_combination -h

/-- Conversely the elliptic equation maps into the central plane quartic. -/
theorem normalization_reverse {q w : ℂ} (h : 4*w^2=q^3-q) :
    equation 0 ((q^2-1)/4) w=0 := by
  unfold equation cubic
  linear_combination (4*w^2+q^3-q)*h/16

/-- The central fibre has no singularity at projective infinity: its Z
partial is -4X³, which cannot vanish at a projective point with Z=W=0. -/
theorem infinity_partial_ne {X : ℂ} (hX : X≠0) : -4*X^3 ≠0 := by
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hX)

end ArithCoh.Parshin.CyclicQuartic
