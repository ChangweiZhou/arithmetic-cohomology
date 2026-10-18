import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.SaturationStress
/-- Signature arithmetic only: no existence assertion for a family. -/
theorem cubic_signature :
    (5*14+9+2:ℕ)=27*3 ∧
    (-2+5*(1/2)+3/4+5/6:ℚ)=25/12 ∧
    ((5/2)/(3*(25/12)):ℚ)=2/5 ∧
    ((9/4)*(25/12)/(5/2):ℚ)=15/8 := by norm_num

theorem corrected_A4_accounting :
    (4-9*(2/5)-3*(1/10):ℚ)=1/10 := by norm_num

theorem corrected_degree_two_signature :
    (14+2*18+4:ℕ)=27*2 ∧
    (-2+1/2+2*(1/2)+9/10:ℚ)=2/5 ∧
    ((1/2+1/10)/(3*(2/5)):ℚ)=1/2 ∧
    ((9/4)*(2/5)/(1/2+1/10):ℚ)=3/2 := by norm_num

/-- The degree-four bookkeeping survivor is still an unconstructed family. -/
theorem quartic_signature :
    (3*14+28+2*18+2:ℕ)=27*4 ∧
    (-2+3*(1/2)+2*(1/2)+5/6:ℚ)=4/3 ∧
    ((3*(1/2)+1)/(3*(4/3)):ℚ)=5/8 ∧
    ((9/4)*(4/3)/(3*(1/2)+1):ℚ)=6/5 := by norm_num

theorem all_listed_signatures_below_target :
    (2/5:ℚ)<3/4 ∧ (1/2:ℚ)<3/4 ∧ (5/8:ℚ)<3/4 ∧
    (15/8:ℚ)>1 ∧ (3/2:ℚ)>1 ∧ (6/5:ℚ)>1 := by norm_num
end ArithCoh.Parshin.SaturationStress
#print axioms ArithCoh.Parshin.SaturationStress.cubic_signature
#print axioms ArithCoh.Parshin.SaturationStress.corrected_A4_accounting
#print axioms ArithCoh.Parshin.SaturationStress.corrected_degree_two_signature
#print axioms ArithCoh.Parshin.SaturationStress.quartic_signature
#print axioms ArithCoh.Parshin.SaturationStress.all_listed_signatures_below_target
