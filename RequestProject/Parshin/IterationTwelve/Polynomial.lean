import RequestProject.Parshin.MovingQuartic.PrimitiveBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve
open Polynomial
open scoped BigOperators
open ArithCoh.Parshin.MovingQuartic

/-- The supplied degree-fifteen parameter polynomial, reusing the previously
checked coefficient data. No geometric discriminant is defined by this name. -/
def P : Polynomial ℤ := ∑ i : Fin 16, C (primitiveCoefficients i)*X^i.val

theorem parameter_pullback : P.comp (X^2)=primitivePolynomial := by
  simp only [P, primitivePolynomial, sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]

theorem candidate_identity (k : ℤ) : candidateBoundary k=100*P.eval (k^2) := by
  rw [candidate_content, ← parameter_pullback, eval_comp]
  simp

theorem specialization_nine : 100*P.eval 9=3493052454045453575247500 := by
  norm_num [P, primitiveCoefficients, candidateCoefficients, eval_finset_sum, Fin.sum_univ_succ]

/-- Real evaluation of precisely the same coefficient list. -/
def value (s : ℝ) : ℝ := ∑ i : Fin 16, (primitiveCoefficients i:ℝ)*s^i.val

theorem integer_value (s : ℤ) : value (s:ℝ)=((P.eval s:ℤ):ℝ) := by
  simp [value,P,eval_finset_sum]

theorem integer_candidate_value (k : ℤ) :
    (candidateBoundary k:ℝ)=100*value ((k:ℝ)^2) := by
  rw [candidate_identity]
  push_cast
  rw [← integer_value]
  norm_cast

def residualBudget (s : ℝ) : ℝ :=
  ∑ i : Fin 15, |(primitiveCoefficients i.castSucc:ℝ)|/s^(15-i.val)

theorem residual_at_threshold : residualBudget 160000 < (67108864:ℝ)/1000 := by
  norm_num [residualBudget, primitiveCoefficients, candidateCoefficients, Fin.sum_univ_succ]

theorem residual_monotone {s : ℝ} (hs : 160000≤s) :
    residualBudget s ≤ residualBudget 160000 := by
  apply Finset.sum_le_sum
  intro i hi
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  exact pow_le_pow_left₀ (by norm_num) hs _

theorem evaluation_split (s : ℝ) :
    value s=67108864*s^15+
      ∑ i : Fin 15, (primitiveCoefficients i.castSucc:ℝ)*s^i.val := by
  unfold value
  rw [Fin.sum_univ_castSucc]
  have hlead : primitiveCoefficients (Fin.last 15)=67108864 := by
    decide
  simp only [Fin.val_castSucc, Fin.val_last, hlead, Int.cast_ofNat]
  ring

theorem normalized_remainder {s : ℝ} (hs : 0<s) :
    |value s-67108864*s^15| ≤ s^15*residualBudget s := by
  rw [evaluation_split]
  simp only [add_sub_cancel_left]
  calc
    _ ≤ ∑ i : Fin 15, |(primitiveCoefficients i.castSucc:ℝ)*s^i.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = s^15*residualBudget s := by
      unfold residualBudget
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_pos (pow_pos hs _)]
      have he : s^15=s^i.val*s^(15-i.val) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : i.val≤15)]
      rw [he]
      field_simp

/-- Uniform, fully quantified leading-term bounds for all real s≥160000. -/
theorem parameter_growth {s : ℝ} (hs : 160000≤s) :
    (999/1000:ℝ)*67108864*s^15 ≤ value s ∧
    value s ≤ (1001/1000:ℝ)*67108864*s^15 := by
  have sp : 0<s := by linarith
  have hb := lt_of_le_of_lt (residual_monotone hs) residual_at_threshold
  have he := normalized_remainder sp
  have hm := mul_le_mul_of_nonneg_left (le_of_lt hb) (le_of_lt (pow_pos sp 15))
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> nlinarith only [hl,hu,hm]

theorem square_parameter_growth {k : ℝ} (hk : 400≤k) :
    (999/1000:ℝ)*67108864*k^30 ≤ value (k^2) ∧
    value (k^2) ≤ (1001/1000:ℝ)*67108864*k^30 := by
  have hs : 160000≤k^2 := by nlinarith
  simpa only [← pow_mul] using parameter_growth hs

/-- Degree-thirty logarithmic lower bound for the actual candidate value.
Identifying its logarithm with a stable node divisor is a separate task. -/
theorem log_candidate_lower {k : ℝ} (hk : 400≤k) :
    30*Real.log k+Real.log (100*67108864*(999/1000:ℝ)) ≤
      Real.log (100*value (k^2)) := by
  have kp : 0<k := by linarith
  have hl := (square_parameter_growth hk).1
  have hl' : (100*67108864*(999/1000:ℝ))*k^30 ≤ 100*value (k^2) := by linarith
  have hlog := Real.log_le_log (by positivity) hl'
  rw [Real.log_mul (by norm_num) (pow_ne_zero 30 (ne_of_gt kp)), Real.log_pow] at hlog
  linarith

end ArithCoh.Parshin.IterationTwelve
