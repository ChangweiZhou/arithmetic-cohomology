import RequestProject.Parshin.FixedSExcess.Exceptional

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.FixedSExcess
open CompactPlucker

def logarithmicScale (N : ℕ) : ℝ := Real.log ((N:ℝ)+2)
def mainSize (N : ℕ) : ℝ := 13*(N:ℝ)*Real.log 5

lemma scale_pos (N : ℕ) : 0<logarithmicScale N := by
  apply Real.log_pos
  have h := Nat.cast_nonneg (α:=ℝ) N
  linarith

lemma log_two_le_scale (N : ℕ) : Real.log 2≤logarithmicScale N := by
  exact Real.log_le_log (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) N; linarith)

lemma valuation_log_bound (p N : ℕ) (hp : p.Prime) (hN : N ≠ 0) :
    (padicValNat p N:ℝ)*Real.log (p:ℝ)≤logarithmicScale N := by
  have hn : 0<N := Nat.pos_of_ne_zero hN
  have hd : p^padicValNat p N≤N := Nat.le_of_dvd hn pow_padicValNat_dvd
  have hr : 0<(p:ℝ)^padicValNat p N := pow_pos (by exact_mod_cast hp.pos) _
  have hl := Real.log_le_log hr (show (p:ℝ)^padicValNat p N≤(N:ℝ)+2 by
    have h : (p:ℝ)^padicValNat p N≤(N:ℝ) := by exact_mod_cast hd
    linarith)
  simpa [Real.log_pow,logarithmicScale] using hl

lemma form_real_bounds (N : ℕ) (hN : N ≠ 0) (i : Fin 4) :
    (5:ℝ)^N/2≤(fourForms (5^N) i:ℝ) ∧
      (fourForms (5^N) i:ℝ)≤8*(5:ℝ)^N := by
  have hx := five_pow_ge N hN
  have hx1 : 1≤5^N := by omega
  have hr : (5:ℝ)^N≥5 := by exact_mod_cast hx
  fin_cases i <;> simp [fourForms,Nat.cast_sub hx1] <;>
    constructor <;> nlinarith

/-- A uniform elementary error bound suffices; no asymptotic size is assumed. -/
theorem log_size_error (N : ℕ) (hN : N ≠ 0) :
    |weightedLogSize N-mainSize N|≤39*Real.log 2 := by
  have hx : 0<(5:ℝ)^N := pow_pos (by norm_num) _
  have h8 : Real.log 8=3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  have hi (i : Fin 4) :
      -Real.log 2≤Real.log (fourForms (5^N) i:ℝ)-(N:ℝ)*Real.log 5 ∧
      Real.log (fourForms (5^N) i:ℝ)-(N:ℝ)*Real.log 5≤3*Real.log 2 := by
    have hb := form_real_bounds N hN i
    have hlow := Real.log_le_log (div_pos hx (by norm_num)) hb.1
    have hhigh := Real.log_le_log (lt_of_lt_of_le (div_pos hx (by norm_num)) hb.1) hb.2
    rw [Real.log_div hx.ne' (by norm_num),Real.log_pow] at hlow
    rw [Real.log_mul (by norm_num) hx.ne',Real.log_pow,h8] at hhigh
    constructor <;> linarith
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  have hp : 0≤Real.log 2 := (Real.log_pos (by norm_num)).le
  unfold weightedLogSize mainSize
  simp [fourWeights,Fin.sum_univ_succ]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Remove the exact exceptional contribution; the moving-prime excess remains. -/
theorem radical_excess_error (N : ℕ) (hN : N ≠ 0) (C : ℝ)
    (hS : weightedExceptional N≤C*logarithmicScale N) :
    |weightedRadical N+weightedExcess N-mainSize N|≤
      (39+C)*logarithmicScale N := by
  have he := log_size_error N hN
  have hs0 : 0≤weightedExceptional N := by
    rw [weighted_exceptional_formula N hN]
    have h2 : 0≤Real.log 2 := (Real.log_pos (by norm_num)).le
    have h3 : 0≤Real.log 3 := (Real.log_pos (by norm_num)).le
    by_cases hn : Even N <;> simp [hn] <;> positivity
  have hL := log_two_le_scale N
  rw [weighted_factorization_split N hN]
  rw [abs_le] at he ⊢
  constructor <;> linarith

/-- Quantified reduction to a moving-prime excess saving, with the exact loss
in the logarithmic error recorded in both directions. -/
theorem moving_saving_reduction (N : ℕ) (c A C : ℝ)
    (h : |weightedRadical N+weightedExcess N-mainSize N|≤C*logarithmicScale N) :
    (weightedExcess N≤mainSize N-c*(N:ℝ)+A*logarithmicScale N →
      c*(N:ℝ)-(A+C)*logarithmicScale N≤weightedRadical N) ∧
    (c*(N:ℝ)-A*logarithmicScale N≤weightedRadical N →
      weightedExcess N≤mainSize N-c*(N:ℝ)+(A+C)*logarithmicScale N) := by
  rw [abs_le] at h
  constructor <;> intro hs <;> linarith

end ArithCoh.Parshin.FixedSExcess
