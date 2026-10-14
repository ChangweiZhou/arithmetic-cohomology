import RequestProject.Parshin.MWDivisionFrobenius.SublinearBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Parameter
open Error
def H (u v : ℝ) := Real.log (max u |v|)

theorem log_max (u v : ℝ) (hu : 0<u) (hv : v ≠ 0) :
    H u v=max (Real.log u) (Real.log |v|) := by
  by_cases hh : u ≤ |v|
  · rw [H,max_eq_right hh,max_eq_right (Real.log_le_log hu hh)]
  · have hle : |v| ≤ u := le_of_not_ge hh
    rw [H,max_eq_left hle,max_eq_left (Real.log_le_log (abs_pos.mpr hv) hle)]

theorem log_ratio (u v : ℝ) (hu : 0<u) (hv : v ≠ 0) :
    Real.log |v/u|=Real.log |v|-Real.log u := by
  rw [abs_div,abs_of_pos hu,Real.log_div (abs_ne_zero.mpr hv) hu.ne']

theorem max_errors (a b : ℝ) : |a-max a b| ≤ |b-a| ∧ |b-max a b| ≤ |b-a| := by
  by_cases h : a ≤ b
  · simp [max_eq_right h,abs_sub_comm]
  · simp [max_eq_left (le_of_not_ge h)]

theorem numerator_denominator_errors (u v : ℝ) (hu : 0<u) (hv : v ≠ 0) :
    |Real.log u-H u v| ≤ |Real.log (|v/u|)| ∧
    |Real.log |v|-H u v| ≤ |Real.log (|v/u|)| := by
  rw [log_max u v hu hv,log_ratio u v hu hv]
  exact max_errors _ _

theorem cusp_log_identity (u v : ℝ) (hu : 0<u) (hDelta : v^4-432*u^4 ≠ 0) :
    Real.log |v^4-432*u^4|=4*Real.log u+Real.log |(v/u)^4-432| := by
  have he : v^4-432*u^4=u^4*((v/u)^4-432) := by field_simp <;> ring
  have hc : (v/u)^4-432 ≠ 0 := by intro h; simp [h] at he; exact hDelta he
  rw [he,abs_mul,abs_of_pos (pow_pos hu 4),
    Real.log_mul (pow_ne_zero _ hu.ne') (abs_ne_zero.mpr hc),Real.log_pow]
  norm_num

/-- All-chamber arithmetic: proximity to 0, infinity and the fixed cusp
roots produces the leading forms of u, v and Delta. -/
theorem parameter_leading_forms {X : Type*} (u v : X → ℝ)
    (hu : ∀ x, 0<u x) (hv : ∀ x, v x ≠ 0) (hDelta : ∀ x, v x^4-432*u x^4 ≠ 0)
    (hHeight : ∀ x, 0 ≤ H (u x) (v x))
    (hRatio : Small (fun x => H (u x) (v x)) (fun x => Real.log |v x/u x|))
    (hCusp : Small (fun x => H (u x) (v x)) (fun x => Real.log |(v x/u x)^4-432|)) :
    Small (fun x => H (u x) (v x)) (fun x => Real.log (u x)-H (u x) (v x)) ∧
    Small (fun x => H (u x) (v x)) (fun x => Real.log |v x|-H (u x) (v x)) ∧
    Small (fun x => H (u x) (v x)) (fun x => Real.log |v x^4-432*u x^4|-4*H (u x) (v x)) := by
  have hlu := upper_of_dominated hRatio (fun x => (numerator_denominator_errors (u x) (v x) (hu x) (hv x)).1)
  have hlv := upper_of_dominated hRatio (fun x => (numerator_denominator_errors (u x) (v x) (hu x) (hv x)).2)
  refine ⟨hlu,hlv,?_⟩
  have h := small_linear_combination hHeight hlu hCusp 4 1
  convert h using 1
  ext x
  rw [cusp_log_identity (u x) (v x) (hu x) (hDelta x)]
  ring

theorem outside_S_leading_forms {X : Type*} (height logV logDelta exceptionV exceptionDelta V Delta : X → ℝ)
    (hHeight : ∀ x, 0 ≤ height x)
    (hV : Small height (fun x => logV x-height x))
    (hDelta : Small height (fun x => logDelta x-4*height x))
    (hExceptionV : Small height exceptionV) (hExceptionDelta : Small height exceptionDelta)
    (hVS : ∀ x, V x=logV x-exceptionV x) (hDeltaS : ∀ x, Delta x=logDelta x-exceptionDelta x) :
    Small height (fun x => V x-height x) ∧ Small height (fun x => Delta x-4*height x) := by
  constructor
  · convert small_linear_combination hHeight hV hExceptionV 1 (-1) using 1
    ext x
    rw [hVS]
    ring
  · convert small_linear_combination hHeight hDelta hExceptionDelta 1 (-1) using 1
    ext x
    rw [hDeltaS]
    ring
end ArithCoh.Parshin.MWDivisionFrobenius.Parameter
