module
public import RequestProject.Parshin.K4Pencil.Polynomials
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.K4Pencil

def lowCoefficient (i : ℕ) : ℤ := match i with
  | 0 => -461689330549653504
  | 1 => 0
  | 2 => 0
  | 3 => -81757485618167808
  | 4 => 8816983743135744
  | 5 => 0
  | 6 => -3343941277581312
  | 7 => 436257008123904
  | 8 => 221194305404928
  | 9 => -38681280774144
  | 10 => 3393309376512
  | 11 => 6722974384128
  | 12 => 314914111488
  | 13 => -341090500608
  | 14 => -60618571776
  | 15 => 388104192
  | 16 => 1144192256
  | 17 => 141769728
  | 18 => 8045632
  | 19 => 228984
  | 20 => 3058
  | _ => 0

theorem coefficient_lower {i : ℕ} (hi : i < 21) :
    -(15:ℝ)*256^(21-i) ≤ (lowCoefficient i : ℝ) := by
  interval_cases i <;> norm_num [lowCoefficient]

theorem D_expansion (n : ℝ) :
    D n = 15*n^21+∑ i ∈ Finset.range 21, (lowCoefficient i : ℝ)*n^i := by
  norm_num [Finset.sum_range_succ, lowCoefficient, D]
  <;> ring

def geometricSum (n : ℝ) := ∑ i ∈ Finset.range 21, (256:ℝ)^(21-i)*n^i

theorem geometric_identity (n : ℝ) :
    (n-256)*geometricSum n = 256*n^21-256^22 := by
  norm_num [geometricSum, Finset.sum_range_succ]
  <;> ring

theorem geometric_bound {n : ℝ} (hn : 1024 ≤ n) : 3*geometricSum n ≤ n^21 := by
  have hpos : 0 ≤ geometricSum n := by
    unfold geometricSum
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have h := geometric_identity n
  have hm : 0 ≤ (n-1024)*geometricSum n := mul_nonneg (by linarith) hpos
  nlinarith

theorem D_growth {n : ℝ} (hn : 1024 ≤ n) : 10*n^21 ≤ D n := by
  have hn0 : 0 ≤ n := by linarith
  have hc : -(15:ℝ)*geometricSum n ≤
      ∑ i ∈ Finset.range 21, (lowCoefficient i : ℝ)*n^i := by
    unfold geometricSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_right (coefficient_lower (Finset.mem_range.mp hi))
      (pow_nonneg hn0 i)
    nlinarith
  have hg := geometric_bound hn
  rw [D_expansion]
  linarith

theorem D_positive {n : ℝ} (hn : 1024 ≤ n) : 0 < D n := by
  have h := D_growth hn
  have hp : 0 < n^21 := pow_pos (by linarith) _
  linarith

theorem log_D_growth {n : ℝ} (hn : 1024 ≤ n) :
    21*Real.log n+Real.log 10 ≤ Real.log (D n) := by
  have hn0 : 0 < n := by linarith
  have h := Real.log_le_log (by positivity : 0 < 10*n^21) (D_growth hn)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h
  linarith
end ArithCoh.Parshin.K4Pencil
