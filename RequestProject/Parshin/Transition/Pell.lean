module
public import RequestProject.Parshin.Transition.Arithmetic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
namespace ArithCoh.Parshin.Transition

def pell : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => let z := pell n; (3*z.1+4*z.2,2*z.1+3*z.2)

theorem pell_norm (n : ℕ) : (pell n).1^2-2*(pell n).2^2 = -1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; nlinarith

theorem pell_positive (n : ℕ) : 0 < (pell n).1 ∧ 0 < (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; constructor <;> omega

theorem pell_growth (n : ℕ) : (n:ℤ)+1 ≤ (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => have hp := pell_positive n; simp only [pell,Nat.cast_add,Nat.cast_one]; omega

theorem pell_primitive (n : ℕ) : Int.gcd (pell n).2 (pell n).1 = 1 := by
  let g := Int.gcd (pell n).2 (pell n).1
  have hu : (g:ℤ) ∣ (pell n).2 := Int.gcd_dvd_left _ _
  have hv : (g:ℤ) ∣ (pell n).1 := Int.gcd_dvd_right _ _
  have hd : (g:ℤ) ∣ (pell n).1^2-2*(pell n).2^2 := dvd_sub (dvd_pow hv (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hu (by norm_num)) 2)
  rw [pell_norm] at hd
  have h1 : (g:ℤ) ∣ 1 := by simpa using (dvd_neg.mp hd)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1)

theorem pell_B (n : ℕ) : B (pell n).2 (pell n).1 = 4*(pell n).2^2-1 := by
  have hn := pell_norm n; unfold B; nlinarith

theorem pell_u_atTop : Tendsto (fun n => ((pell n).2:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h := pell_growth n
  exact_mod_cast (show (n:ℤ) ≤ (pell n).2 by omega)

theorem pell_log_atTop : Tendsto (fun n => Real.log ((pell n).2:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp pell_u_atTop

/-- The bounded logarithmic offset is proved from 3u² ≤ B ≤ 4u². -/
theorem pell_log_offset (n : ℕ) :
    0 ≤ Real.log (B (pell n).2 (pell n).1:ℝ)-2*Real.log ((pell n).2:ℝ) ∧
    Real.log (B (pell n).2 (pell n).1:ℝ)-2*Real.log ((pell n).2:ℝ) ≤ Real.log 4 := by
  have hp : (0:ℝ) < (pell n).2 := by exact_mod_cast (pell_positive n).2
  have hp1 : (1:ℝ) ≤ (pell n).2 := by exact_mod_cast (show 1 ≤ (pell n).2 by have h := (pell_positive n).2; omega)
  have hB : (B (pell n).2 (pell n).1:ℝ) = 4*((pell n).2:ℝ)^2-1 := by exact_mod_cast pell_B n
  have hlo : ((pell n).2:ℝ)^2 ≤ (B (pell n).2 (pell n).1:ℝ) := by nlinarith
  have hhi : (B (pell n).2 (pell n).1:ℝ) ≤ 4*((pell n).2:ℝ)^2 := by linarith
  have hl := Real.log_le_log (pow_pos hp 2) hlo
  have hh := Real.log_le_log ((pow_pos hp 2).trans_le hlo) hhi
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by norm_num) (pow_pos hp 2).ne',Real.log_pow] at hh
  norm_num at hl hh
  constructor <;> linarith
end ArithCoh.Parshin.Transition
