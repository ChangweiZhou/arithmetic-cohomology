import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.FocusedSectionsDenominator.Polynomials
open Polynomial

def character : ℚ[X] := -3*X^7 -336*X^5 +16128*X^3 +331776*X
def characterA : ℚ[X] := 3283*X^5 +250880*X^3 -8166144*X
def characterB : ℚ[X] := -469*X^6 -50848*X^4 +2661120*X^2 +37748736
def characterDerivative : ℚ[X] := -21*X^6 -1680*X^4 +48384*X^2 +331776

theorem character_derivative : character.derivative=characterDerivative := by
  simp [character, characterDerivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem character_bezout : characterA*character+characterB*characterDerivative=12524124635136 := by
  unfold characterA characterB character characterDerivative
  ring

theorem character_separable : character.Separable := by
  rw [separable_def, character_derivative]
  refine ⟨C (1/12524124635136)*characterA, C (1/12524124635136)*characterB, ?_⟩
  rw [show (C (1/12524124635136)*characterA)*character+(C (1/12524124635136)*characterB)*characterDerivative =
      C (1/12524124635136)*(characterA*character+characterB*characterDerivative) by ring, character_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem character_degree : character.natDegree=7 := by
  unfold character
  compute_degree!

def sourceCover : ℚ[X] := -X^5 -160*X^3 -2304*X
def sourceCoverA : ℚ[X] := 175*X^3 +15600*X
def sourceCoverB : ℚ[X] := -35*X^4 -5360*X^2 -49152
def sourceCoverDerivative : ℚ[X] := -5*X^4 -480*X^2 -2304

theorem sourceCover_derivative : sourceCover.derivative=sourceCoverDerivative := by
  simp [sourceCover, sourceCoverDerivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem sourceCover_bezout : sourceCoverA*sourceCover+sourceCoverB*sourceCoverDerivative=113246208 := by
  unfold sourceCoverA sourceCoverB sourceCover sourceCoverDerivative
  ring

theorem sourceCover_separable : sourceCover.Separable := by
  rw [separable_def, sourceCover_derivative]
  refine ⟨C (1/113246208)*sourceCoverA, C (1/113246208)*sourceCoverB, ?_⟩
  rw [show (C (1/113246208)*sourceCoverA)*sourceCover+(C (1/113246208)*sourceCoverB)*sourceCoverDerivative =
      C (1/113246208)*(sourceCoverA*sourceCover+sourceCoverB*sourceCoverDerivative) by ring, sourceCover_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem sourceCover_degree : sourceCover.natDegree=5 := by
  unfold sourceCover
  compute_degree!

def etaCover : ℚ[X] := 3*X^2 -144
def etaCoverA : ℚ[X] := -2
def etaCoverB : ℚ[X] := X
def etaCoverDerivative : ℚ[X] := 6*X

theorem etaCover_derivative : etaCover.derivative=etaCoverDerivative := by
  simp [etaCover, etaCoverDerivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem etaCover_bezout : etaCoverA*etaCover+etaCoverB*etaCoverDerivative=288 := by
  unfold etaCoverA etaCoverB etaCover etaCoverDerivative
  ring

theorem etaCover_separable : etaCover.Separable := by
  rw [separable_def, etaCover_derivative]
  refine ⟨C (1/288)*etaCoverA, C (1/288)*etaCoverB, ?_⟩
  rw [show (C (1/288)*etaCoverA)*etaCover+(C (1/288)*etaCoverB)*etaCoverDerivative =
      C (1/288)*(etaCoverA*etaCover+etaCoverB*etaCoverDerivative) by ring, etaCover_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem etaCover_degree : etaCover.natDegree=2 := by
  unfold etaCover
  compute_degree!

def normalPlus : ℚ[X] := 2*X^6 +3*X^4 -3*X^2 -2
def normalPlusA : ℚ[X] := 60*X^4 +12*X^2 -54
def normalPlusB : ℚ[X] := -10*X^5 -7*X^3 +23*X
def normalPlusDerivative : ℚ[X] := 12*X^5 +12*X^3 -6*X

theorem normalPlus_derivative : normalPlus.derivative=normalPlusDerivative := by
  simp [normalPlus, normalPlusDerivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem normalPlus_bezout : normalPlusA*normalPlus+normalPlusB*normalPlusDerivative=108 := by
  unfold normalPlusA normalPlusB normalPlus normalPlusDerivative
  ring

theorem normalPlus_separable : normalPlus.Separable := by
  rw [separable_def, normalPlus_derivative]
  refine ⟨C (1/108)*normalPlusA, C (1/108)*normalPlusB, ?_⟩
  rw [show (C (1/108)*normalPlusA)*normalPlus+(C (1/108)*normalPlusB)*normalPlusDerivative =
      C (1/108)*(normalPlusA*normalPlus+normalPlusB*normalPlusDerivative) by ring, normalPlus_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem normalPlus_degree : normalPlus.natDegree=6 := by
  unfold normalPlus
  compute_degree!

theorem normalPlus_bezout_constant_unit_17 : Nat.Coprime 108 17 := by decide +kernel

theorem normalPlus_bezout_constant_unit_90040339 : Nat.Coprime 108 90040339 := by decide +kernel

def normalMinus : ℚ[X] := 8*X^6 -6*X^4 -3*X^2 +1
def normalMinusA : ℚ[X] := -240*X^4 +24*X^2 +54
def normalMinusB : ℚ[X] := 40*X^5 -14*X^3 -23*X
def normalMinusDerivative : ℚ[X] := 48*X^5 -24*X^3 -6*X

theorem normalMinus_derivative : normalMinus.derivative=normalMinusDerivative := by
  simp [normalMinus, normalMinusDerivative, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X, derivative_ofNat, C_ofNat, C_1]
  ring

theorem normalMinus_bezout : normalMinusA*normalMinus+normalMinusB*normalMinusDerivative=54 := by
  unfold normalMinusA normalMinusB normalMinus normalMinusDerivative
  ring

theorem normalMinus_separable : normalMinus.Separable := by
  rw [separable_def, normalMinus_derivative]
  refine ⟨C (1/54)*normalMinusA, C (1/54)*normalMinusB, ?_⟩
  rw [show (C (1/54)*normalMinusA)*normalMinus+(C (1/54)*normalMinusB)*normalMinusDerivative =
      C (1/54)*(normalMinusA*normalMinus+normalMinusB*normalMinusDerivative) by ring, normalMinus_bezout]
  rw [← C_ofNat, ← C_mul]
  norm_num

theorem normalMinus_degree : normalMinus.natDegree=6 := by
  unfold normalMinus
  compute_degree!

theorem normalMinus_bezout_constant_unit_17 : Nat.Coprime 54 17 := by decide +kernel

theorem normalMinus_bezout_constant_unit_90040339 : Nat.Coprime 54 90040339 := by decide +kernel

def branchBezoutA : ℚ[X] := -3*X
def branchBezoutB : ℚ[X] := -X^4 -208*X^2 -12288
theorem source_eta_disjoint_certificate : branchBezoutA*sourceCover+branchBezoutB*etaCover=1769472 := by
  unfold branchBezoutA branchBezoutB sourceCover etaCover
  ring

end ArithCoh.Parshin.FocusedSectionsDenominator.Polynomials
