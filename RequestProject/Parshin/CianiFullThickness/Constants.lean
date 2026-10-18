module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential
public import RequestProject.Parshin.CompletionCompactType.Ledger
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
noncomputable section

theorem log_cutoffs : Real.log 512001 < 13147/1000 ∧
    Real.log 2 < 6932/10000 ∧ Real.log Real.pi < 1146/1000 := by
  have h1 : (512001:ℝ) < ∑ k ∈ Finset.range 61, (13147/1000:ℝ)^k / (Nat.factorial k) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : (2:ℝ) < ∑ k ∈ Finset.range 13, (6932/10000:ℝ)^k / (Nat.factorial k) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : (22/7:ℝ) < ∑ k ∈ Finset.range 15, (1146/1000:ℝ)^k / (Nat.factorial k) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e1 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13147/1000) 61
  have e2 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6932/10000) 13
  have e3 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1146/1000) 15
  have hpi : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]
  exact ⟨(Real.log_lt_iff_lt_exp (by norm_num)).2 (lt_of_lt_of_le h1 e1),
    (Real.log_lt_iff_lt_exp (by norm_num)).2 (lt_of_lt_of_le h2 e2),
    (Real.log_lt_iff_lt_exp Real.pi_pos).2 (lt_trans hpi (lt_of_lt_of_le h3 e3))⟩

def B : ℝ := Real.log 512001+14
def CH : ℝ := 3*Real.log 512001+42+6*Real.log 8
def CW : ℝ := 3*Real.log 512001+112*Real.log 2+30*Real.log Real.pi+323/8

theorem log_eight : Real.log 8 = 3*Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 3
  norm_num at h
  exact h

theorem constant_accounting :
    CH+12*Real.log (2*Real.pi)-ArithCoh.Parshin.CompletionCompactType.L3 = CW := by
  unfold CH CW ArithCoh.Parshin.CompletionCompactType.L3
  rw [log_eight, Real.log_mul (by norm_num) Real.pi_ne_zero]
  ring

theorem CH_lt_94 : CH < 94 := by
  obtain ⟨hk,h2,hpi⟩ := log_cutoffs
  unfold CH
  rw [log_eight]
  linarith

theorem CW_lt_192 : CW < 192 := by
  obtain ⟨hk,h2,hpi⟩ := log_cutoffs
  unfold CW
  linarith

theorem lower_wall_cost : -ArithCoh.Parshin.CompletionCompactType.L3 < 76 := by
  obtain ⟨hk,h2,hpi⟩ := log_cutoffs
  unfold ArithCoh.Parshin.CompletionCompactType.L3
  linarith

theorem small_modular_certificate : (88/7:ℝ)+2400/9801+1 < 14 := by norm_num

theorem large_modular_certificate : (240/9984:ℝ) < 1/2 := by norm_num
end
end ArithCoh.Parshin.CianiFullThickness
