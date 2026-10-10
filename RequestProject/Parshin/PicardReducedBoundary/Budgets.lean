import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardReducedBoundary

/-- Integrality of the node thickness forces the minimum ramification divisor. -/
theorem minimum_ramification (e k : ℕ) (h : 6∣e*k) : 6/Nat.gcd 6 k∣e := by
  have hm : k*e ≡ k*0 [MOD 6] := by
    simp only [Nat.mul_zero, Nat.ModEq]
    simpa [Nat.mul_comm] using Nat.mod_eq_zero_of_dvd h
  have hc := hm.cancel_left_div_gcd (by decide : 0<6)
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Nat.ModEq, Nat.zero_mod] using hc

theorem ramification_lower (e k : ℕ) (he : 0<e) (h : 6∣e*k) :
    6≤Nat.gcd 6 k*e := by
  have hle := Nat.le_of_dvd he (minimum_ramification e k h)
  have hg : Nat.gcd 6 k*(6/Nat.gcd 6 k)=6 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left 6 k)
  nlinarith

/-- Degree-normalized count and thickness: only the integer thickness equations,
nonnegative residue weights and degree sum enter this arithmetic theorem. -/
theorem local_budgets {ι : Type*} (S : Finset ι) (e n : ι→ℕ) (f : ι→ℝ)
    (k : ℕ) (d L : ℝ) (hd : 0<d) (hL : 0≤L)
    (hf : ∀ w ∈ S, 0≤f w) (he : ∀ w ∈ S, 0<e w)
    (hn : ∀ w ∈ S, 6*n w=e w*k)
    (hdegree : ∑ w ∈ S, (e w:ℝ)*f w=d) :
    L/d*(∑ w ∈ S, (n w:ℝ)*f w)=(k:ℝ)/6*L ∧
    0≤L/d*(∑ w ∈ S, f w) ∧
    L/d*(∑ w ∈ S, f w)≤(Nat.gcd 6 k:ℝ)/6*L := by
  have ht : (∑ w ∈ S, (n w:ℝ)*f w)=(k:ℝ)/6*d := by
    rw [←hdegree,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hh : 6*(n w:ℝ)=(e w:ℝ)*(k:ℝ) := by exact_mod_cast hn w hw
    linear_combination (f w/6)*hh
  have hr : 6*(∑ w ∈ S, f w)≤(Nat.gcd 6 k:ℝ)*d := by
    rw [←hdegree,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    have hh : (6:ℝ)≤(Nat.gcd 6 k:ℝ)*(e w:ℝ) := by
      exact_mod_cast ramification_lower (e w) k (he w hw) ⟨n w,(hn w hw).symm⟩
    nlinarith [hf w hw]
  refine ⟨?_,?_,?_⟩
  · rw [ht]; field_simp
  · exact mul_nonneg (div_nonneg hL hd.le) (Finset.sum_nonneg hf)
  · have hc := mul_le_mul_of_nonneg_right hr hL
    rw [show L/d*(∑ w ∈ S, f w)=(L*(∑ w ∈ S, f w))/d by ring]
    apply (div_le_iff₀ hd).mpr
    nlinarith


/-- Reduced defect keeps the independent same-metric thick bound explicit. -/
theorem reduced_growth (W D R delta B gap : ℝ)
    (hB : |W-3*(D+delta)|≤B) (hg : gap≤3*(D-R)) :
    gap-B≤W-3*(R+delta) := by
  have hlow := (abs_le.mp hB).1
  linarith
end ArithCoh.Parshin.PicardReducedBoundary
