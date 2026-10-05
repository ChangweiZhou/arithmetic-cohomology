module
public import RequestProject.Parshin.FreyPrimitive
public import Mathlib.Data.Nat.Factorization.Basic

/-! # The odd-part size estimate with actual natural integers

The parity and divisibility steps are proved from Nat.Coprime and Mathlib's
prime-factorization complement, rather than being assumed for an abstract N.
-/
set_option autoImplicit false

@[expose] public section
namespace ArithCoh.Parshin

theorem frey_odd_part_size {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : c = a+b) (hab : Nat.Coprime a b) : c ≤ 2*(ordCompl[2] (a*b*c)) := by
  have hn : 0 < ordCompl[2] (a*b*c) := Nat.ordCompl_pos 2 (by rw [hc]; positivity)
  by_cases hc2 : 2 ∣ c
  · have hna : ¬2 ∣ a := by
      intro h
      have hbb : 2 ∣ b := by
        rw [Nat.dvd_iff_mod_eq_zero] at *
        omega
      have hcop := hab.of_dvd h hbb
      norm_num at hcop
    have hnb : ¬2 ∣ b := by
      intro h
      have haa : 2 ∣ a := by
        rw [Nat.dvd_iff_mod_eq_zero] at *
        omega
      have hcop := hab.of_dvd haa h
      norm_num at hcop
    have hnab : ¬2 ∣ a*b := fun h => (Nat.prime_two.dvd_mul.mp h).elim hna hnb
    have hdiv := Nat.dvd_ordCompl_of_dvd_not_dvd (show a*b ∣ a*b*c from ⟨c,rfl⟩) hnab
    have hle : a*b ≤ ordCompl[2] (a*b*c) := Nat.le_of_dvd hn hdiv
    have ha1 : 1 ≤ a := ha
    have hb1 : 1 ≤ b := hb
    have hA : a ≤ a*b := by nlinarith [mul_le_mul_of_nonneg_left hb1 (Nat.zero_le a)]
    have hB : b ≤ a*b := by nlinarith [mul_le_mul_of_nonneg_right ha1 (Nat.zero_le b)]
    omega
  · have hdiv := Nat.dvd_ordCompl_of_dvd_not_dvd
      (show c ∣ a*b*c from ⟨a*b,by ring⟩) hc2
    have hle := Nat.le_of_dvd hn hdiv
    omega

theorem frey_odd_log_budget {a b c : ℕ} {Δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c = a+b) (hab : Nat.Coprime a b)
    (hnodes : Real.log ((ordCompl[2] (a*b*c) : ℕ) : ℝ) ≤ Δ) :
    Real.log (c:ℝ) ≤ Δ+Real.log 2 := by
  apply odd_discriminant_log _ _ _ hnodes
  · exact_mod_cast (show 0 < c by omega)
  · exact_mod_cast (Nat.ordCompl_pos 2 (show a*b*c ≠ 0 by rw [hc]; positivity))
  · exact_mod_cast frey_odd_part_size ha hb hc hab
end ArithCoh.Parshin
