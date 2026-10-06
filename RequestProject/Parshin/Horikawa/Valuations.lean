module
public import RequestProject.Parshin.Horikawa.Regression
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Horikawa

theorem integer_power_order {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) (n : ℕ) :
    padicValInt p (z^n) = n*padicValInt p z := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [padicValInt,Int.natAbs_pow]
  exact padicValNat.pow n (Int.natAbs_ne_zero.mpr hz)

theorem odd_prime_two_order {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValInt p 2 = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  have hn : ¬ p ∣ 2 := by
    intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact_mod_cast hn

theorem residual_unit {p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (p:ℤ) ∣ s) :
    ¬ (p:ℤ) ∣ 1-4*s^4 := by
  intro h
  have hd : (p:ℤ) ∣ 4*s^4 := dvd_mul_of_dvd_right (dvd_pow hs (by norm_num : (4:ℕ) ≠ 0)) 4
  have h1 : (p:ℤ) ∣ 1 := by
    have hh := dvd_add h hd
    simpa using hh
  have hn : p ∣ 1 := by exact_mod_cast h1
  exact hp.not_dvd_one hn

theorem discriminant_order {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {s : ℤ} (hs0 : s ≠ 0) (hs : (p:ℤ) ∣ s) :
    padicValInt p (explicitDiscriminant s) = 28*padicValInt p s := by
  letI : Fact p.Prime := ⟨hp⟩
  have hu := residual_unit hp hs
  have hu0 : 1-4*s^4 ≠ 0 := by intro h; apply hu; rw [h]; exact dvd_zero _
  unfold explicitDiscriminant
  rw [padicValInt.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hs0)) (pow_ne_zero _ hu0),
    padicValInt.mul (by norm_num) (pow_ne_zero _ hs0),
    integer_power_order hp (by norm_num : (2:ℤ) ≠ 0),integer_power_order hp hs0,
    integer_power_order hp hu0,odd_prime_two_order hp hp2,padicValInt.eq_zero_of_not_dvd hu]
  omega

theorem double_conic_specialization {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : 0 < N) :
    padicValInt p (explicitDiscriminant ((p:ℤ)^N)) = 28*N := by
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [discriminant_order hp hp2 (pow_ne_zero _ hp0) (dvd_pow_self _ (Nat.ne_of_gt hN)),
    integer_power_order hp hp0,padicValInt.self hp.one_lt]
  omega

theorem pure_model_order {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValInt p ((2:ℤ)^40*(p:ℤ)^(36*N)) = 36*N := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValInt.mul (by norm_num) (pow_ne_zero _ hp0),integer_power_order hp (by norm_num : (2:ℤ) ≠ 0),
    integer_power_order hp hp0,odd_prime_two_order hp hp2,padicValInt.self hp.one_lt]
  omega
end ArithCoh.Parshin.Horikawa
