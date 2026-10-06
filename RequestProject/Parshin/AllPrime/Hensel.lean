module
public import RequestProject.Parshin.AllPrime.Taylor
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

/-- Elementary lifting suffices: the inverse of the derivative modulo five
is three. No bounded-valuation hypothesis is used. -/
theorem five_root_lift {k : ℕ} (hk : 1 ≤ k) {r : ℤ}
    (hr : (5:ℤ) ∣ r-4) (hroot : (5:ℤ)^k ∣ D r) :
    ∃ s : ℤ, (5:ℤ) ∣ s-4 ∧ (5:ℤ)^(k+1) ∣ D s := by
  rcases hroot with ⟨c,hc⟩
  rcases derivative_mod_five hr with ⟨z,hz⟩
  have hz' : parameterDerivative r = 2+5*z := by linarith
  let t : ℤ := -3*c
  let s : ℤ := r+5^k*t
  refine ⟨s,?_,?_⟩
  · have hpow : (5:ℤ) ∣ (5:ℤ)^k := dvd_pow_self _ (by omega)
    have hsum := dvd_add hr (hpow.mul_right t)
    convert hsum using 1 <;> dsimp [s] <;> ring
  · have hlin : D r+(5:ℤ)^k*t*parameterDerivative r =
        (5:ℤ)^(k+1)*(c*(-1-3*z)) := by
      rw [hc,hz',pow_succ]
      dsimp [t]
      ring
    have hpower : (5:ℤ)^(k+1) ∣ (5:ℤ)^(2*k) := pow_dvd_pow _ (by omega)
    have htail : (5:ℤ)^(k+1) ∣ ((5:ℤ)^k*t)^2*taylorRemainder r ((5:ℤ)^k*t) := by
      have he : ((5:ℤ)^k*t)^2*taylorRemainder r ((5:ℤ)^k*t) =
          (5:ℤ)^(2*k)*(t^2*taylorRemainder r ((5:ℤ)^k*t)) := by
        rw [mul_pow,← pow_mul,Nat.mul_comm k 2,mul_assoc]
      rw [he]
      exact hpower.mul_right _
    have h := D_taylor r ((5:ℤ)^k*t)
    rw [hlin] at h
    rw [show s = r+(5:ℤ)^k*t from rfl,h]
    exact dvd_add (dvd_mul_right _ _) htail

theorem five_roots_all_orders : ∀ k : ℕ, 1 ≤ k →
    ∃ r : ℤ, (5:ℤ) ∣ r-4 ∧ (5:ℤ)^k ∣ D r := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk
    by_cases h : k = 0
    · subst k
      refine ⟨4,by norm_num,?_⟩
      norm_num [D]
    · rcases ih (by omega) with ⟨r,hr,hroot⟩
      exact five_root_lift (by omega) hr hroot

theorem five_exact_valuation {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℤ, D n ≠ 0 ∧ padicValInt 5 (D n) = k := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases five_roots_all_orders (k+1) (by omega) with ⟨r,hr,hroot⟩
  have hnd := derivative_not_dvd_five hr
  have hdr : parameterDerivative r ≠ 0 := by
    intro hz
    rw [hz] at hnd
    exact hnd (dvd_zero _)
  have hpow : (5:ℤ)^k ≠ 0 := by positivity
  have hpc : padicValInt 5 ((5:ℤ)^k) = k := by
    simp only [padicValInt,Int.natAbs_pow]
    exact padicValNat.prime_pow k
  have hval : padicValInt 5 ((5:ℤ)^k*parameterDerivative r) = k := by
    rw [padicValInt.mul hpow hdr,hpc,padicValInt.eq_zero_of_not_dvd hnd,Nat.add_zero]
  have htail : (5:ℤ)^(k+1) ∣ ((5:ℤ)^k)^2*taylorRemainder r ((5:ℤ)^k) := by
    rw [← pow_mul]
    exact (pow_dvd_pow (5:ℤ) (by omega : k+1 ≤ k*2)).mul_right _
  have hdiff : (5:ℤ)^(k+1) ∣ D (r+(5:ℤ)^k)-(5:ℤ)^k*parameterDerivative r := by
    have h := dvd_add hroot htail
    rw [D_taylor]
    convert h using 1 <;> ring
  have h := valuation_stable (p := 5) (mul_ne_zero hpow hdr)
    (by rw [hval]; exact hdiff)
  rw [hval] at h
  exact ⟨r+(5:ℤ)^k,h⟩

theorem five_valuation_beyond_threshold (k : ℕ) (hk : 1 ≤ k) (N : ℤ) :
    ∃ n : ℤ, N ≤ n ∧ D n ≠ 0 ∧ padicValInt 5 (D n) = k := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases five_exact_valuation hk with ⟨n,hn,hval⟩
  let m : ℤ := 5^(k+1)
  let t : ℤ := |n|+|N|+1
  have hm : 1 ≤ m := by
    have h : 0 < m := by dsimp [m]; positivity
    omega
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨n+m*t,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hm ht
    dsimp [t] at h
    nlinarith [neg_abs_le n,le_abs_self N]
  · have hd : m ∣ D (n+m*t)-D n := by
      apply D_congruent
      have he : n+m*t-n = m*t := by ring
      rw [he]
      exact dvd_mul_right _ _
    have h := valuation_stable (p := 5) hn (by rw [hval]; exact hd)
    rw [hval] at h
    exact h
end ArithCoh.Parshin.AllPrime
