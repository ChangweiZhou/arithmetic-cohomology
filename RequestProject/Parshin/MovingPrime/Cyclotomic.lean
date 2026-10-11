import RequestProject.Parshin.CompactPlucker.RadicalExcess
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Pow
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.MovingPrime
open CompactPlucker

def ladderFactor (r : ℕ) : ℕ := 5^(2^r)+1

/-- Every ladder level has an odd prime divisor, produced from its odd half. -/
theorem ladder_prime_exists (r : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ ladderFactor r := by
  have hm : ladderFactor r % 4 = 2 := by
    simp [ladderFactor,Nat.add_mod,Nat.pow_mod]
  have he : ladderFactor r = 2*(ladderFactor r/2) := by omega
  have hp : 0<2^r := pow_pos (by decide) r
  have hbig : 5 ≤ 5^(2^r) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [ha,pow_succ]
    have : 0<5^a := pow_pos (by decide) a
    omega
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show ladderFactor r/2 ≠ 1 by
    unfold ladderFactor at he ⊢; omega)
  refine ⟨q,hq,?_,dvd_trans hd (⟨2,he.trans (Nat.mul_comm _ _)⟩)⟩
  intro hq2
  subst q
  have : (ladderFactor r/2)%2=0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- Exact multiplicative order, rather than a bound on a fixed prime valuation. -/
theorem ladder_prime_order (r q : ℕ) (hq:q.Prime) (h2:q ≠ 2)
    (hd:q ∣ ladderFactor r) : orderOf (5:ZMod q)=2^(r+1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hminus : (5:ZMod q)^(2^r)= -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (ladderFactor r) q).mpr hd
    push_cast [ladderFactor] at hz
    linear_combination hz
  have hne : (-1:ZMod q) ≠ 1 := by
    intro hh
    have hz : (2:ZMod q)=0 := by linear_combination -hh
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  apply orderOf_eq_of_pow_and_pow_div_prime (pow_pos (by decide) _)
  · rw [pow_succ,pow_mul,hminus]; norm_num
  · intro p hp hd'
    have hp2 : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow hd')
    subst p
    rw [pow_succ,Nat.mul_div_left,hminus] <;> try norm_num
    exact hne

/-- A prime at level r is congruent to 1 modulo 2^(r+1). -/
theorem ladder_prime_size (r q : ℕ) (hq:q.Prime) (h2:q ≠ 2)
    (hd:q ∣ ladderFactor r) : 2^(r+1)+1 ≤ q := by
  letI : Fact q.Prime := ⟨hq⟩
  have h5 : (5:ZMod q) ≠ 0 := by
    intro hz
    have hminus : (5:ZMod q)^(2^r)= -1 := by
      have ht := (ZMod.natCast_eq_zero_iff (ladderFactor r) q).mpr hd
      push_cast [ladderFactor] at ht
      linear_combination ht
    rw [hz,zero_pow (Nat.ne_of_gt (pow_pos (by decide) r))] at hminus
    have : (1:ZMod q)=0 := by linear_combination hminus
    exact one_ne_zero this
  have hdiv := ZMod.orderOf_dvd_card_sub_one h5
  rw [ladder_prime_order r q hq h2 hd] at hdiv
  have hh := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) hdiv
  omega

/-- Distinct levels force distinct moving primes. -/
theorem ladder_levels_distinct (r t q : ℕ) (hq:q.Prime) (h2:q ≠ 2)
    (hr:q ∣ ladderFactor r) (ht:q ∣ ladderFactor t) : r=t := by
  have hh := (ladder_prime_order r q hq h2 hr).symm.trans
    (ladder_prime_order t q hq h2 ht)
  have := (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) hh
  omega
/-- All levels whose order divides N divide the actual first sequence. -/
theorem ladder_prime_divides_sequence (r q N : ℕ) (hq:q.Prime) (h2:q ≠ 2)
    (hd:q ∣ ladderFactor r) (hN:2^(r+1) ∣ N) : q ∣ 5^N-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpow : (5:ZMod q)^N=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ladder_prime_order r q hq h2 hd]
    exact hN
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (show 1≤5^N from Nat.one_le_pow N 5 (by decide)),Nat.cast_pow,Nat.cast_one]
  change (5:ZMod q)^N-1=0
  rw [hpow,sub_self]

/-- A certified moving prime at each level r>=1, excluding the fixed exceptional set. -/
theorem moving_ladder_prime (r : ℕ) (hr:1≤r) :
    ∃ q : ℕ, q.Prime ∧ q ∉ exceptionalPrimes ∧ q ∣ ladderFactor r ∧
      2^(r+1)+1≤q ∧ orderOf (5:ZMod q)=2^(r+1) := by
  obtain ⟨q,hq,h2,hd⟩ := ladder_prime_exists r
  have hb := ladder_prime_size r q hq h2 hd
  have h4 : 4≤2^(r+1) := by
    calc
      4 = (2:ℕ)^2 := by norm_num
      _ ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : q ≠ 5 := by
    intro hh
    subst q
    have hm := Nat.mod_eq_zero_of_dvd hd
    have hex : 0<2^r := pow_pos (by decide) _
    simp [ladderFactor,Nat.add_mod,Nat.pow_mod,Nat.zero_pow hex] at hm
  refine ⟨q,hq,?_,hd,hb,ladder_prime_order r q hq h2 hd⟩
  simp only [exceptionalPrimes,Finset.mem_insert,Finset.mem_singleton,not_or]
  exact ⟨h2,by omega,h5⟩
end ArithCoh.Parshin.MovingPrime
