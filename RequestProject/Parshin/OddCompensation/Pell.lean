module
public import RequestProject.Parshin.OddCompensation.Arithmetic
public import RequestProject.Parshin.Transition.Asymptotics
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.OddCompensation

/-- Norm-two Pell sequence from the attachment; distinct from the norm-minus-one
sequence in `Parshin.Transition`. Coordinates are (u,v). -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1,2)
  | n+1 => let z := pell n; (3*z.1+2*z.2,4*z.1+3*z.2)

theorem pell_norm (n : ℕ) : (pell n).2^2 = 2*(pell n).1^2+2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; nlinarith [sq_nonneg ((pell n).1), sq_nonneg ((pell n).2)]

theorem pell_parity (n : ℕ) : (pell n).1 % 2 = 1 ∧ (pell n).2 % 2 = 0 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp [pell, Nat.add_mod, Nat.mul_mod, ih.1, ih.2]

theorem pell_positive (n : ℕ) : 0 < (pell n).1 ∧ 0 < (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; constructor <;> omega

theorem pell_growth (n : ℕ) : n+1 ≤ (pell n).1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => have hp := pell_positive n; simp only [pell]; omega

theorem pell_coprime (n : ℕ) : (pell n).1.Coprime (pell n).2 := by
  let g := Nat.gcd (pell n).1 (pell n).2
  have hu : (g:ℤ) ∣ ((pell n).1:ℤ) := by exact_mod_cast Nat.gcd_dvd_left (pell n).1 (pell n).2
  have hv : (g:ℤ) ∣ ((pell n).2:ℤ) := by exact_mod_cast Nat.gcd_dvd_right (pell n).1 (pell n).2
  have hd : (g:ℤ) ∣ ((pell n).2:ℤ)^2-2*((pell n).1:ℤ)^2 :=
    dvd_sub (dvd_pow hv (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hu (by norm_num)) 2)
  have hn : ((pell n).2:ℤ)^2 = 2*((pell n).1:ℤ)^2+2 := by exact_mod_cast pell_norm n
  have htwo : (g:ℤ) ∣ 2 := by convert hd using 1 <;> nlinarith [hn]
  have hgn : g ∣ 2 := by exact_mod_cast htwo
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hgn with hg | hg
  · exact hg
  · have hud : 2 ∣ (pell n).1 := by simpa [← hg] using Nat.gcd_dvd_left (pell n).1 (pell n).2
    have hp := (pell_parity n).1
    rw [Nat.dvd_iff_mod_eq_zero] at hud
    omega

theorem pell_Q (n : ℕ) : Q (pell n).1 (pell n).2 = -4*(2*((pell n).1:ℤ)^2+1) := by
  have hn : ((pell n).2:ℤ)^2 = 2*((pell n).1:ℤ)^2+2 := by exact_mod_cast pell_norm n
  unfold Q
  nlinarith [sq_nonneg (((pell n).2:ℤ)^2-2*((pell n).1:ℤ)^2-2)]

theorem pell_oddPart_Q (n : ℕ) : oddPart (Q (pell n).1 (pell n).2) = 2*(pell n).1^2+1 := by
  rw [pell_Q, show -4*(2*((pell n).1:ℤ)^2+1) = -(4*(2*((pell n).1:ℤ)^2+1)) by ring,
    oddPart_neg, oddPart_four_mul]
  have hn : ¬ (2:ℤ) ∣ (2*((pell n).1:ℤ)^2+1) := by
    rw [Int.dvd_iff_emod_eq_zero]
    simp [Int.add_emod, Int.mul_emod]
  rw [oddPart_eq _ hn]
  norm_cast

theorem pell_Hodd (n : ℕ) : Hodd (pell n).1 = Real.log ((pell n).1:ℝ) := by
  unfold Hodd oddNat
  have hn : ¬ 2 ∣ (pell n).1 := by
    rw [Nat.dvd_iff_mod_eq_zero, (pell_parity n).1]; norm_num
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ (by norm_num)).mpr (Or.inr hn)]

theorem pell_Dodd (n : ℕ) : Dodd (pell n).1 (pell n).2 =
    2*Real.log (2*((pell n).1:ℝ)^2+1) := by
  unfold Dodd
  rw [pell_oddPart_Q]
  push_cast
  rfl

theorem pell_log_atTop : Tendsto (fun n => Real.log ((pell n).1:ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (show n ≤ (pell n).1 by have h := pell_growth n; omega)

theorem pell_log_offset (n : ℕ) :
    0 ≤ Real.log (2*((pell n).1:ℝ)^2+1)-2*Real.log ((pell n).1:ℝ) ∧
    Real.log (2*((pell n).1:ℝ)^2+1)-2*Real.log ((pell n).1:ℝ) ≤ Real.log 3 := by
  have hp : (0:ℝ) < (pell n).1 := by exact_mod_cast (pell_positive n).1
  have hp1 : (1:ℝ) ≤ (pell n).1 := by exact_mod_cast (show 1 ≤ (pell n).1 by have h := pell_positive n; omega)
  have hlo : ((pell n).1:ℝ)^2 ≤ 2*((pell n).1:ℝ)^2+1 := by nlinarith
  have hhi : 2*((pell n).1:ℝ)^2+1 ≤ 3*((pell n).1:ℝ)^2 := by nlinarith
  have hl := Real.log_le_log (pow_pos hp 2) hlo
  have hh := Real.log_le_log ((pow_pos hp 2).trans_le hlo) hhi
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by norm_num) (pow_pos hp 2).ne', Real.log_pow] at hh
  norm_num at hl hh
  constructor <;> linarith

theorem pell_Dodd_offset (n : ℕ) :
    |Dodd (pell n).1 (pell n).2-4*Real.log ((pell n).1:ℝ)| ≤ 2*Real.log 3 := by
  rw [pell_Dodd]
  obtain ⟨hl, hh⟩ := pell_log_offset n
  apply abs_le.mpr
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]

/-- The 1/4 endpoint is attained along a proved primitive, divergent sequence. -/
theorem pell_sharpness :
    Tendsto (fun n => Hodd (pell n).1 / Dodd (pell n).1 (pell n).2) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun n => Dodd (pell n).1 (pell n).2) atTop atTop := by
  constructor
  · apply ArithCoh.Parshin.Transition.bounded_ratio_limit pell_log_atTop
      (by norm_num : (4:ℝ) ≠ 0) (a := 1) (CF := 0) ?_ pell_Dodd_offset
    intro n; rw [pell_Hodd]; simp
  · exact ArithCoh.Parshin.Transition.denominator_atTop pell_log_atTop (by norm_num : (0:ℝ) < 4) pell_Dodd_offset

theorem no_smaller_compensation (c C : ℝ)
    (h : ∀ n, Hodd (pell n).1 ≤ c*Dodd (pell n).1 (pell n).2+C) : (1/4:ℝ) ≤ c :=
  ArithCoh.Parshin.Transition.no_smaller_coefficient pell_sharpness.2 pell_sharpness.1 h

theorem pell_height (n : ℕ) : max (2*(pell n).1) (pell n).2 = 2*(pell n).1 := by
  apply max_eq_left
  have hn := pell_norm n
  have hp := (pell_positive n).1
  nlinarith

theorem pell_height_offset (n : ℕ) :
    |Real.log (max (2*(pell n).1) (pell n).2:ℝ)-Real.log ((pell n).1:ℝ)| ≤ Real.log 2 := by
  have hm : max (2*((pell n).1:ℝ)) ((pell n).2:ℝ) = 2*((pell n).1:ℝ) := by
    exact_mod_cast pell_height n
  rw [hm]
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (ne_of_gt (pell_positive n).1))]
  simp [abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem pell_height_sharpness :
    Tendsto (fun n => Dodd (pell n).1 (pell n).2 /
      Real.log (max (2*(pell n).1) (pell n).2:ℝ)) atTop (𝓝 (4:ℝ)) := by
  convert ArithCoh.Parshin.Transition.bounded_ratio_limit pell_log_atTop
    (by norm_num : (1:ℝ) ≠ 0) (a := 4) pell_Dodd_offset
    (by simpa using pell_height_offset) using 1 <;> norm_num

/-- A uniform lower height coefficient cannot exceed 4, even with an additive constant. -/
theorem height_coefficient_optimal (c C : ℝ)
    (h : ∀ n, c*Real.log (max (2*(pell n).1) (pell n).2:ℝ) ≤
      Dodd (pell n).1 (pell n).2+C) : c ≤ 4 := by
  have hL : Tendsto (fun n => Real.log (max (2*(pell n).1) (pell n).2:ℝ)) atTop atTop :=
    ArithCoh.Parshin.Transition.denominator_atTop pell_log_atTop (by norm_num : (0:ℝ) < 1)
      (by simpa using pell_height_offset)
  have hC := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ : ℕ => le_refl C))
    (Eventually.of_forall (fun _ : ℕ => le_refl C)) hL
  have hlim := pell_height_sharpness.add hC
  have hh : ∀ᶠ n in atTop, c ≤ Dodd (pell n).1 (pell n).2 /
      Real.log (max (2*(pell n).1) (pell n).2:ℝ) +
      C/Real.log (max (2*(pell n).1) (pell n).2:ℝ) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    rw [← add_div]
    exact (le_div_iff₀ hn).mpr (h n)
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hh

end ArithCoh.Parshin.OddCompensation
