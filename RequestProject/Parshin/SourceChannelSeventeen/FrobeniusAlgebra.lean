import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.SourceChannelSeventeen.Frobenius
instance prime43 : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
variable {K : Type*} [Field K] [CharZero K]
theorem characteristic_relation (F : K) (hF : F ≠ 0)
    (h : F^4+84*F^2+1849=0) : (F+43/F)^2=2 := by
  field_simp
  linear_combination h

theorem point_count_coefficient :
    ((2018-(43^2+1):ℤ)+0^2)/2=84 := by norm_num

theorem constant_coefficient : (43:ℤ)^2=1849 := by norm_num

theorem ordinary_coefficient : ¬43 ∣ (84:ℕ) := by decide +kernel

theorem elliptic_trace_zero : (43:ℤ)+1-44=0 := by norm_num

theorem complementary_second_trace :
    (43^2+1-2104 : ℤ)=(43^2+1-1936)+(43^2+1-2018) := by norm_num

def cartier : Matrix (Fin 2) (Fin 2) (ZMod 43) := !![40,14;21,3]
theorem cartier_square : cartier*cartier=(2:ZMod 43) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 43)) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cartier,Matrix.mul_apply,Fin.sum_univ_two] <;> decide +kernel

def rmNumerator : Matrix (Fin 2) (Fin 2) (ZMod 43) := !![-4,-10;28,4]
theorem cartier_matches_rm : cartier= (-(1:ZMod 43)/(13:ZMod 43)) • rmNumerator := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cartier,rmNumerator] <;> decide +kernel
theorem specialization_parameter :
    (21:ZMod 43)^2*(2^2+16)= -(2:ZMod 43)*(2^2+144) := by decide +kernel

theorem specialization_kappa : (13:ZMod 43)^2=3*((2:ZMod 43)^2-48) := by decide +kernel

theorem ordered_prym_nonsplit : ∀ t : ZMod 43, t^2 ≠ 29 := by decide +kernel

theorem specialization_smooth_exclusion : (21:ZMod 43)^4-432 ≠ 0 := by decide +kernel

end ArithCoh.Parshin.SourceChannelSeventeen.Frobenius
