import RequestProject.Parshin.FixedSExcess.Separation

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FixedSExcess
open CompactPlucker

lemma moving_prime_ge (q : ℕ) (hq : q.Prime) (hs : q ∉ exceptionalPrimes) : 7≤q := by
  by_contra h
  have hl : q<7 := by omega
  interval_cases q
  all_goals try norm_num [exceptionalPrimes] at hq hs
  all_goals first
    | exact (by decide : ¬Nat.Prime 0) hq
    | exact (by decide : ¬Nat.Prime 1) hq
    | exact (by decide : ¬Nat.Prime 4) hq
    | exact (by decide : ¬Nat.Prime 6) hq

lemma natural_form_cast (N : ℕ) (hN : N ≠ 0) (i : Fin 4) :
    linearForm i ((5:ℤ)^N)=(fourForms (5^N) i:ℤ) := by
  have hx : 1≤5^N := by
    have hh : 1<5^N := Nat.one_lt_pow hN (by decide)
    omega
  fin_cases i <;> simp [linearForm,coefficients,constants,fourForms,Nat.cast_sub hx,
    Matrix.cons_val_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,sub_eq_add_neg]

/-- Actual natural-number factors have disjoint supports outside the fixed set. -/
theorem factors_disjoint (N q : ℕ) (hN : N ≠ 0) (hq : q.Prime)
    (hs : q ∉ exceptionalPrimes) (i j : Fin 4) (hij : i ≠ j) :
    ¬(q ∣ fourForms (5^N) i ∧ q ∣ fourForms (5^N) j) := by
  intro ⟨hi,hj⟩
  apply moving_prime_separation q hq (moving_prime_ge q hq hs) i j hij ((5:ℤ)^N)
  rw [natural_form_cast N hN i,natural_form_cast N hN j]
  exact ⟨by exact_mod_cast hi,by exact_mod_cast hj⟩

/-- An outside prime contributes to at most one factor's valuation. -/
theorem valuation_support_unique (N q : ℕ) (hN : N ≠ 0) (hq : q.Prime)
    (hs : q ∉ exceptionalPrimes) (i j : Fin 4)
    (hi : (fourForms (5^N) i).factorization q ≠ 0)
    (hj : (fourForms (5^N) j).factorization q ≠ 0) : i=j := by
  by_contra hij
  rw [Nat.factorization_def _ hq] at hi hj
  apply factors_disjoint N q hN hq hs i j hij
  exact ⟨dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hi),
    dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hj)⟩

end ArithCoh.Parshin.FixedSExcess
