module
public import RequestProject.Parshin.Transition.Endpoints
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OcticPrym

structure Parameter where
  u : ℤ
  v : ℤ
  v_pos : 0 < v
  u_ne : u ≠ 0
  different : u ≠ v
  primitive : Int.gcd u v = 1

def M (u v : ℤ) : ℝ := max |(u:ℝ)| (v:ℝ)
def B (u v : ℤ) : ℤ := u*v*(u-v)
def H (z : Parameter) : ℝ := Real.log (M z.u z.v)

theorem product_nonzero (z : Parameter) : B z.u z.v ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero z.u_ne z.v_pos.ne') (sub_ne_zero.mpr z.different)

theorem size_bounds {u v : ℤ} (hv : 0 < v) (hu : u ≠ 0) (hne : u ≠ v) :
    (M u v)^2/2 ≤ |(B u v:ℝ)| ∧ |(B u v:ℝ)| ≤ 2*(M u v)^3 := by
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hup : (1:ℝ) ≤ |(u:ℝ)| := by
    have ha : (1:ℤ) ≤ |u| := by
      rcases lt_or_gt_of_ne hu with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast ha
  have hp : 0 ≤ |(u:ℝ)| := abs_nonneg _
  have hb : |(B u v:ℝ)| = |(u:ℝ)| * (v:ℝ)*|(u:ℝ)-(v:ℝ)| := by
    simp [B,abs_mul,abs_of_pos (show (0:ℝ)<v by linarith)]
  have hM : 0 ≤ M u v := le_trans hp (le_max_left _ _)
  have h1 : |(u:ℝ)| ≤ M u v := le_max_left _ _
  have h2 : (v:ℝ) ≤ M u v := le_max_right _ _
  have h3 : |(u:ℝ)-(v:ℝ)| ≤ 2*M u v := by
    have h := abs_sub (u:ℝ) (v:ℝ)
    rw [abs_of_pos (show (0:ℝ)<v by linarith)] at h
    linarith
  constructor
  · by_cases hs : u < 0
    · have hs' : (u:ℝ) < 0 := by exact_mod_cast hs
      rw [abs_of_neg hs'] at hup
      rw [abs_of_neg hs',abs_of_neg (show (u:ℝ)-(v:ℝ)<0 by linarith)] at hb
      rcases le_total (-(u:ℝ)) (v:ℝ) with h | h
      · rw [M,abs_of_neg hs',max_eq_right h]
        nlinarith [mul_nonneg (show 0 ≤ -(u:ℝ)-1 by linarith) (show 0 ≤ (v:ℝ)^2 by positivity),mul_nonneg (sq_nonneg (u:ℝ)) (show (0:ℝ) ≤ v by linarith)]
      · rw [M,abs_of_neg hs',max_eq_left h]
        nlinarith [mul_nonneg (show 0 ≤ (v:ℝ)-1 by linarith) (show 0 ≤ (u:ℝ)^2 by positivity),mul_nonneg (show 0 ≤ -(u:ℝ) by linarith) (sq_nonneg (v:ℝ))]
    · have hu1 : 1 ≤ u := by omega
      have hu1' : (1:ℝ) ≤ u := by exact_mod_cast hu1
      rw [abs_of_pos (show (0:ℝ)<u by linarith)] at hb
      rcases lt_or_gt_of_ne hne with h | h
      · have hgap : (1:ℝ) ≤ (v:ℝ)-(u:ℝ) := by exact_mod_cast (show 1 ≤ v-u by omega)
        have hv2 : (2:ℝ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
        rw [M,abs_of_pos (show (0:ℝ)<u by linarith),max_eq_right (by linarith)]
        rw [abs_of_neg (show (u:ℝ)-(v:ℝ)<0 by linarith)] at hb
        have he : (v:ℝ)-1 ≤ (u:ℝ)*((v:ℝ)-(u:ℝ)) := by
          nlinarith [mul_nonneg (show 0 ≤ (u:ℝ)-1 by linarith) (show 0 ≤ (v:ℝ)-(u:ℝ)-1 by linarith)]
        have hh := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ v by linarith)
        nlinarith
      · have hgap : (1:ℝ) ≤ (u:ℝ)-(v:ℝ) := by exact_mod_cast (show 1 ≤ u-v by omega)
        have hu2 : (2:ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
        rw [M,abs_of_pos (show (0:ℝ)<u by linarith),max_eq_left (by linarith)]
        rw [abs_of_pos (show (0:ℝ)<(u:ℝ)-(v:ℝ) by linarith)] at hb
        have he : (u:ℝ)-1 ≤ (v:ℝ)*((u:ℝ)-(v:ℝ)) := by
          nlinarith [mul_nonneg (show 0 ≤ (v:ℝ)-1 by linarith) (show 0 ≤ (u:ℝ)-(v:ℝ)-1 by linarith)]
        have hh := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ u by linarith)
        nlinarith
  · rw [hb]
    calc
      _ ≤ M u v * M u v * (2*M u v) := by gcongr
      _ = _ := by ring

theorem log_bounds (z : Parameter) :
    2*H z-Real.log 2 ≤ Real.log (|(B z.u z.v:ℝ)|) ∧
    Real.log (|(B z.u z.v:ℝ)|) ≤ 3*H z+Real.log 2 := by
  have hM : 0 < M z.u z.v := lt_of_lt_of_le (by exact_mod_cast z.v_pos) (le_max_right _ _)
  have hB : 0 < |(B z.u z.v:ℝ)| := abs_pos.mpr (by exact_mod_cast product_nonzero z)
  obtain ⟨hl,hu⟩ := size_bounds z.v_pos z.u_ne z.different
  have hl' := Real.log_le_log (by positivity : 0 < (M z.u z.v)^2/2) hl
  have hu' := Real.log_le_log hB hu
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hl'
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hu'
  exact ⟨hl',by simpa [H,add_comm] using hu'⟩
end ArithCoh.Parshin.OcticPrym
