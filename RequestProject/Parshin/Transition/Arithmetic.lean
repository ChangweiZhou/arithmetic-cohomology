module
public import RequestProject.Parshin.Horikawa
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Transition

def A (u v : ℤ) : ℤ := v^2-2*u^2
def B (u v : ℤ) : ℤ := v^2+2*u^2
def P (u v : ℤ) : ℤ := v^4-4*u^4

theorem factorization (u v : ℤ) : P u v = A u v * B u v := by unfold P A B; ring

/-- No primitivity is required for this irrationality argument. -/
theorem A_ne_zero {u v : ℤ} (hu : u ≠ 0) : A u v ≠ 0 := by
  intro h
  have he : (v:ℝ)^2 = 2*(u:ℝ)^2 := by exact_mod_cast (show v^2 = 2*u^2 by simpa [A,sub_eq_zero] using h)
  have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  have hs : (|(v:ℝ)/(u:ℝ)|)^2 = 2 := by rw [sq_abs,div_pow]; apply (div_eq_iff (pow_ne_zero 2 huR)).mpr; exact he
  have hh : Real.sqrt 2 = |(v:ℝ)/(u:ℝ)| := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ),abs_nonneg ((v:ℝ)/(u:ℝ))]
  apply irrational_sqrt_two.ne_rat (|(v:ℚ)/(u:ℚ)|)
  simpa using hh

theorem norm_form_bounds {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    (1:ℝ) ≤ |(A u v:ℝ)| ∧
    0 < (B u v:ℝ) ∧
    2*(u:ℝ)^2 ≤ (B u v:ℝ) ∧
    (u:ℝ)^2+(v:ℝ)^2 ≤ (B u v:ℝ) ∧
    (B u v:ℝ) ≤ 2*((u:ℝ)^2+(v:ℝ)^2) := by
  have ha : (1:ℝ) ≤ |(A u v:ℝ)| := by exact_mod_cast Int.one_le_abs (A_ne_zero hu)
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hv2 : 0 < (v:ℝ)^2 := pow_pos hvR 2
  norm_num [B] at *
  refine ⟨ha,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),hv2]

theorem log_factorization {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    Real.log |(P u v:ℝ)| = Real.log |(A u v:ℝ)|+Real.log (B u v:ℝ) := by
  have hb := (norm_form_bounds hu hv).2.1
  rw [factorization,Int.cast_mul,abs_mul,abs_of_pos hb,Real.log_mul (by exact_mod_cast abs_ne_zero.mpr (A_ne_zero hu)) hb.ne']

theorem logarithmic_bounds {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    0 ≤ Real.log |(A u v:ℝ)| ∧
    2*Real.log |(u:ℝ)| ≤ Real.log (B u v:ℝ) ∧
    0 ≤ Real.log (B u v:ℝ)-Real.log ((u:ℝ)^2+(v:ℝ)^2) ∧
    Real.log (B u v:ℝ)-Real.log ((u:ℝ)^2+(v:ℝ)^2) ≤ Real.log 2 := by
  obtain ⟨ha,hb,hub,hqb,hbq⟩ := norm_form_bounds hu hv
  have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hq : 0 < (u:ℝ)^2+(v:ℝ)^2 := by positivity
  have h1 := Real.log_le_log (sq_pos_of_ne_zero huR) (show (u:ℝ)^2 ≤ (B u v:ℝ) by nlinarith [sq_nonneg (u:ℝ)])
  rw [Real.log_pow] at h1
  have hAlog := Real.log_nonneg ha
  have h2 := Real.log_le_log hq hqb
  have h3 := Real.log_le_log hb hbq
  rw [Real.log_mul (by norm_num) hq.ne'] at h3
  refine ⟨hAlog,?_,by linarith,by linarith⟩
  simpa only [Real.log_abs] using h1

theorem log_height_bound {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    2*Real.log (max |(u:ℝ)| (v:ℝ)) ≤ Real.log (B u v:ℝ) := by
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hm : 0 < max |(u:ℝ)| (v:ℝ) := lt_max_of_lt_right hvR
  have hb := (norm_form_bounds hu hv).2.1
  have hsq : (max |(u:ℝ)| (v:ℝ))^2 ≤ (B u v:ℝ) := by
    rcases le_total |(u:ℝ)| (v:ℝ) with h|h
    · rw [max_eq_right h]; norm_num [B]; nlinarith [sq_nonneg (u:ℝ)]
    · rw [max_eq_left h,sq_abs]; norm_num [B]; nlinarith [sq_nonneg (u:ℝ),sq_nonneg (v:ℝ),sq_pos_of_pos hvR]
  have hl := Real.log_le_log (sq_pos_of_pos hm) hsq
  simpa [Real.log_pow,abs_of_pos hm] using hl
end ArithCoh.Parshin.Transition
