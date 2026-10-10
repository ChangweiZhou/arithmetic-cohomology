import Mathlib.Tactic

/-! Exact coordinate and rational-section scalar rescaling. This does not
identify a coordinate calculation with a global metrized Hodge line. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDelignePetri
variable {K : Type*} [Field K]

theorem equation_rescaling (a b t e X Y : K) (ha : a^4=t) (hb : b^3=t)
    (he : t*e=a) :
    (b*Y)^3-((a*X)^4+a*X+t)=t*(Y^3-(X^4+1+e*X)) := by
  rw [mul_pow,mul_pow,ha,hb]
  linear_combination X*he

lemma scaled_parameter_fourth (a t e : K) (ht : t≠0) (ha : a^4=t) (he : t*e=a) :
    t^3*e^4=1 := by
  apply mul_left_cancel₀ ht
  calc
    t*(t^3*e^4)=(t*e)^4 := by ring
    _=t := by rw [he,ha]
    _=t*1 := by ring

theorem discriminant_rescaling (a t e : K) (ht : t≠0) (ha : a^4=t) (he : t*e=a) :
    256*t^3-27=t^3*(256-27*e^4) := by
  have h := scaled_parameter_fourth a t e ht ha he
  linear_combination 27*h

/-- Wedge of dx/y², x dx/y², dx/y has this scalar under x=aX,y=bY. -/
theorem hodge_wedge_scalar (a b : K) (hb : b≠0) :
    (a/b^2)*(a^2/b^2)*(a/b)=a^4/b^5 := by
  field_simp <;> ring

lemma hodge_wedge_reduced (a b t : K) (ha : a^4=t) (hb : b^3=t) :
    a^4/b^5=(b^2)⁻¹ := by
  rw [ha,←hb]
  simp only [div_eq_mul_inv, pow_succ, mul_inv_rev]
  by_cases h : b=0
  · simp [h]
  · field_simp <;> ring

/-- The independently normalized ninth Hodge section has no residual
parameter scalar in these explicit frames. -/
theorem sigma_rescaling (a b t e : K) (ht : t≠0) (hb0 : b≠0)
    (ha : a^4=t) (hb : b^3=t) (he : t*e=a) :
    (256*t^3-27)^2*((a/b^2)*(a^2/b^2)*(a/b))^9=(256-27*e^4)^2 := by
  rw [hodge_wedge_scalar a b hb0,hodge_wedge_reduced a b t ha hb,
    discriminant_rescaling a t e ht ha he,←hb]
  field_simp <;> ring

end ArithCoh.Parshin.PicardDelignePetri
