import RequestProject.Parshin.Transition.Asymptotics

/-!
The norm +1 Pell path approaching the double-conic critical value 1/2.
This is a different sequence from Transition.pell, whose norm is -1.
No stable-model or analytic plumbing identification is asserted here.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConicPell

/-- Coordinates are (v,u), starting at the identity unit 1. -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => let z := pell n; (3*z.1+4*z.2, 2*z.1+3*z.2)

theorem pell_norm (n : ℕ) : (pell n).1^2 - 2*(pell n).2^2 = 1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; nlinarith

theorem pell_positive (n : ℕ) : 0 < (pell n).1 ∧ 0 ≤ (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; constructor <;> omega

theorem pell_numerator_positive (n : ℕ) : 0 < (pell (n+1)).2 := by
  have h := pell_positive n
  simp only [pell]
  omega

theorem pell_growth (n : ℕ) : (n:ℤ)+1 ≤ (pell n).1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    have h := pell_positive n
    simp only [pell, Nat.cast_add, Nat.cast_one]
    omega

theorem pell_primitive (n : ℕ) : Int.gcd (pell n).2 (pell n).1 = 1 := by
  let g := Int.gcd (pell n).2 (pell n).1
  have hu : (g:ℤ) ∣ (pell n).2 := Int.gcd_dvd_left _ _
  have hv : (g:ℤ) ∣ (pell n).1 := Int.gcd_dvd_right _ _
  have hd : (g:ℤ) ∣ (pell n).1^2 - 2*(pell n).2^2 :=
    dvd_sub (dvd_pow hv (by norm_num))
      (dvd_mul_of_dvd_right (dvd_pow hu (by norm_num)) 2)
  rw [pell_norm] at hd
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)

def denominator (n : ℕ) : ℝ := (pell n).1
def parameter (n : ℕ) : ℝ := ((pell n).2:ℝ)^2 / denominator n^2
def nodeLength (n : ℕ) : ℝ := -Real.log |parameter n - (1/2:ℝ)|

theorem denominator_pos (n : ℕ) : 0 < denominator n := by
  dsimp [denominator]
  exact_mod_cast (pell_positive n).1

theorem parameter_offset (n : ℕ) :
    parameter n - (1/2:ℝ) = -(1 / (2*denominator n^2)) := by
  have hn : denominator n^2 - 2*((pell n).2:ℝ)^2 = 1 := by
    dsimp [denominator]
    exact_mod_cast pell_norm n
  unfold parameter
  have hv := (denominator_pos n).ne'
  field_simp
  nlinarith

theorem parameter_range (n : ℕ) : 0 ≤ parameter n ∧ parameter n < (1/2:ℝ) := by
  constructor
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  · have h := parameter_offset n
    have hv := denominator_pos n
    have hp : 0 < 1 / (2*denominator n^2) := by positivity
    linarith

theorem nodeLength_exact (n : ℕ) :
    nodeLength n = 2*Real.log (denominator n) + Real.log 2 := by
  have hv := denominator_pos n
  have hp : 0 < 1 / (2*denominator n^2) := by positivity
  unfold nodeLength
  rw [parameter_offset, abs_neg, abs_of_pos hp,
    Real.log_div (by norm_num) (mul_pos (by norm_num) (pow_pos hv 2)).ne',
    Real.log_one, Real.log_mul (by norm_num) (pow_pos hv 2).ne', Real.log_pow]
  ring

theorem nodeLength_pos (n : ℕ) : 0 < nodeLength n := by
  have hv : 1 ≤ denominator n := by
    dsimp [denominator]
    exact_mod_cast (show (1:ℤ) ≤ (pell n).1 by have h := pell_positive n; omega)
  rw [nodeLength_exact]
  have hl := Real.log_nonneg hv
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  linarith

theorem denominator_atTop : Tendsto denominator atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  dsimp [denominator]
  exact_mod_cast (show (n:ℤ) ≤ (pell n).1 by have h := pell_growth n; omega)

theorem denominator_log_atTop :
    Tendsto (fun n => Real.log (denominator n)) atTop atTop :=
  Real.tendsto_log_atTop.comp denominator_atTop

theorem parameter_limit : Tendsto parameter atTop (𝓝 (1/2:ℝ)) := by
  have hp : Tendsto (fun n => denominator n^2) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) denominator_atTop
    have hv : 1 ≤ denominator n := by
      dsimp [denominator]
      exact_mod_cast (show (1:ℤ) ≤ (pell n).1 by have h := pell_positive n; omega)
    nlinarith
  have hi := tendsto_inv_atTop_zero.comp hp
  have hq : Tendsto (fun n => 1/(2*denominator n^2)) atTop (𝓝 (0:ℝ)) := by
    simpa only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm, zero_mul] using hi.div_const 2
  have ht := (tendsto_const_nhds (x := (1/2:ℝ))).sub hq
  simp only [sub_zero] at ht
  apply ht.congr
  intro n
  linarith [parameter_offset n]

theorem nodeLength_atTop : Tendsto nodeLength atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (Real.log 2)
    (denominator_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  exact h.congr (fun n => (nodeLength_exact n).symm)

end ArithCoh.Parshin.PrymDoubleConicPell
