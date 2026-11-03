import RequestProject.Parshin.PicardXLB.ClusterDiscriminant
import RequestProject.Parshin.IterationFortyOneB.Ramification
import RequestProject.Parshin.IterationFortyOneB.ThreeAdicDiscriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open ArithCoh.Parshin.IterationForty ArithCoh.Parshin.IterationFortyOneB

/-- An actual sixth root has exactly one sixth of the additive p-adic order. -/
theorem sixth_root_order {p : ℕ} [Fact p.Prime] {s d : ℚ}
    (hs : s≠0) (hd : s^6=d) :
    (padicValRat p s:ℚ)=(padicValRat p d:ℚ)/6 := by
  rw [←hd,padicValRat.pow hs]
  push_cast
  ring

/-- Dividing an integral smoothing order by the extension index cancels the
index. The geometric identification of that order is an explicit input. -/
theorem normalized_thickness {e k n : ℕ} (he : 0<e)
    (hn : (n:ℚ)=(e:ℚ)*(k:ℚ)/6) :
    (n:ℚ)/(e:ℚ)=(k:ℚ)/6 ∧ 6/Nat.gcd 6 k∣e := by
  constructor
  · rw [hn]
    have hne : (e:ℚ)≠0 := by exact_mod_cast he.ne'
    field_simp
    <;> ring
  · exact minimum_index_dvd (smoothing_order_divisibility hn)

/-- Arithmetic realization of the least admissible pair (e,n). This does not
adjoin a uniformizer root or construct a valued-field extension. -/
theorem minimum_pair (k : ℕ) :
    (0<6/Nat.gcd 6 k) ∧
    ((k/Nat.gcd 6 k:ℕ):ℚ)=((6/Nat.gcd 6 k:ℕ):ℚ)*(k:ℚ)/6 := by
  have hg : 0<Nat.gcd 6 k := Nat.gcd_pos_of_pos_left k (by norm_num)
  have hg6 : Nat.gcd 6 k≤6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 6 k)
  have he : 0<6/Nat.gcd 6 k := Nat.div_pos hg6 hg
  have hi : (6/Nat.gcd 6 k)*k=6*(k/Nat.gcd 6 k) := by
    calc
      _=(6/Nat.gcd 6 k)*(Nat.gcd 6 k*(k/Nat.gcd 6 k)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right 6 k)]
      _=_ := by rw [←mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left 6 k)]
  refine ⟨he,?_⟩
  have hq : ((6/Nat.gcd 6 k:ℕ):ℚ)*(k:ℚ)=6*((k/Nat.gcd 6 k:ℕ):ℚ) := by
    exact_mod_cast hi
  linarith

/-- Existing ramification of the original base must also be divided out. -/
theorem absolute_normalized_thickness (k e₀ e n : ℚ)
    (he : e≠0) (he₀ : e₀≠0) (hn : n=e*k/6) :
    n/(e*e₀)=k/(6*e₀) := by rw [hn];field_simp <;> ring

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Kernel-certified genuine 5-adic valuations of all six supplied examples. -/
theorem five_adic_examples :
    padicValInt 5 (integralDelta 3)=1 ∧
    padicValInt 5 (integralDelta 23)=2 ∧
    padicValInt 5 (integralDelta 98)=3 ∧
    padicValInt 5 (integralDelta 348)=4 ∧
    padicValInt 5 (integralDelta 1598)=5 ∧
    padicValInt 5 (integralDelta 7848)=6 := by
  norm_num only [integralDelta]
  repeat' constructor
  all_goals apply valuation_eq_of_exact_divisibility <;> norm_num

/-- The minimum-index list is an arithmetic result, not a field construction. -/
theorem minimum_index_examples :
    (List.range 6).map (fun i => 6/Nat.gcd 6 (i+1))=[6,3,2,3,6,1] := by decide

end ArithCoh.Parshin.PicardXLB
