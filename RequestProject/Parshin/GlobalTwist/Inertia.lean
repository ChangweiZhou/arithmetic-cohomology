import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.GlobalTwist

def index (k : ℕ) := 6/Nat.gcd 6 k
def twistedIndex (k : ℕ) := if k%2=0 then index k else Nat.lcm 2 (index (k+3))

theorem index_periodic (k : ℕ) : index (k%6)=index k := by
  unfold index
  rw [Nat.gcd_rec 6 (k%6),Nat.gcd_rec 6 k]
  simp

theorem twisted_periodic (k : ℕ) : twistedIndex (k%6)=twistedIndex k := by
  have hp : (k%6)%2=k%2 := by omega
  have hs : index (k%6+3)=index (k+3) := by
    unfold index
    rw [Nat.gcd_rec 6 (k%6+3),Nat.gcd_rec 6 (k+3)]
    have h : (k%6+3)%6=(k+3)%6 := by omega
    rw [h]
  unfold twistedIndex
  rw [hp,index_periodic,hs]

theorem six_residue_table : ∀ k : Fin 6, twistedIndex k.val=index k.val := by decide

/-- Valuation-matched twisting preserves the stable index at ALL depths,
not merely the first 300 tested integers. The geometric index inputs are
encoded in the definitions, not proved by this arithmetic theorem. -/
theorem every_depth_preserved (k : ℕ) : twistedIndex k=index k := by
  have h := six_residue_table ⟨k%6,Nat.mod_lt k (by decide)⟩
  simpa only [twisted_periodic,index_periodic] using h

theorem stable_cover_signature :
    (6*(-2)+4*(6-1):ℤ)=2*5-2 ∧
    (6*(1/3):ℚ)=2 ∧ (6*(2/3):ℚ)=4 ∧ (9*2:ℚ)=6+3*4 := by norm_num

theorem unchanged_geometric_ratios :
    (-2+4*(5/6)+1/2:ℚ)=11/6 ∧
    (-2+4*(5/6):ℚ)=4/3 ∧
    ((9/4)*(11/6):ℚ)=33/8 ∧
    ((9/4)*(4/3):ℚ)=3 ∧
    ((9/4)*8/6:ℚ)=3 ∧
    ((9/4)*(8/3)/2:ℚ)=3 ∧
    (1/(3*(4/3)):ℚ)=1/4 := by norm_num
end ArithCoh.Parshin.GlobalTwist
#print axioms ArithCoh.Parshin.GlobalTwist.index_periodic
#print axioms ArithCoh.Parshin.GlobalTwist.twisted_periodic
#print axioms ArithCoh.Parshin.GlobalTwist.six_residue_table
#print axioms ArithCoh.Parshin.GlobalTwist.every_depth_preserved
#print axioms ArithCoh.Parshin.GlobalTwist.stable_cover_signature
#print axioms ArithCoh.Parshin.GlobalTwist.unchanged_geometric_ratios
