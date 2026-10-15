import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
/-- Binary modular exponentiation with a kernel-proved specification. -/
def fastMod (n a e : ℕ) : ℕ :=
  if he : e=0 then 1%n else
    let b := fastMod n a (e/2)
    if e%2=0 then (b*b)%n else ((b*b)%n*a)%n
termination_by e

theorem fastMod_spec (n a e : ℕ) : fastMod n a e=a^e%n := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [fastMod]
    split_ifs with he hp
    · simp [he]
    · rw [ih (e/2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num))]
      have ee : e=2*(e/2) := by omega
      conv_rhs => rw [ee,Nat.mul_comm 2 (e/2),pow_mul]
      simp [pow_two,Nat.mul_mod,Nat.mod_mod]
    · rw [ih (e/2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num))]
      have ee : e=2*(e/2)+1 := by omega
      conv_rhs => rw [ee,pow_add,Nat.mul_comm 2 (e/2),pow_mul]
      simp [pow_two,Nat.mul_mod,Nat.mod_mod]

theorem cast_fastMod (n a e : ℕ) : (fastMod n a e : ZMod n)=(a : ZMod n)^e := by
  rw [fastMod_spec,ZMod.natCast_mod,Nat.cast_pow]

theorem prime_divisor_mem (ps : List ℕ) (hps : ∀ q ∈ ps, Nat.Prime q)
    (q : ℕ) (hq : Nat.Prime q) (hdiv : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => simp at hdiv; exact (hq.ne_one hdiv).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hdiv
    rcases hq.dvd_mul.mp hdiv with hp|ht
    · have hh := (Nat.dvd_prime (hps p (by simp))).mp hp
      rcases hh with hh|hh
      · exact (hq.ne_one hh).elim
      · simp [hh]
    · exact List.mem_cons_of_mem p (ih (fun r hr => hps r (by simp [hr])) ht)

/-- Finite Lucas/Pratt certificate, using an explicit complete factor list. -/
theorem lucas_certificate (n a : ℕ) (ps : List ℕ)
    (hfactor : ps.prod=n-1) (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hpow : fastMod n a (n-1)=1)
    (hshort : ∀ q ∈ ps, fastMod n a ((n-1)/q) ≠ 1) (hn : 1<n) : Nat.Prime n := by
  apply lucas_primality n (a : ZMod n)
  · rw [← cast_fastMod,hpow]; simp
  · intro q hq hdiv
    have hmem := prime_divisor_mem ps hprime q hq (by rwa [hfactor])
    intro he
    have hh : (fastMod n a ((n-1)/q) : ZMod n)=1 := by rw [cast_fastMod]; exact he
    haveI : NeZero n := ⟨by omega⟩
    haveI : Fact (1<n) := ⟨hn⟩
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast,ZMod.val_one] at hv
    have hb : fastMod n a ((n-1)/q)<n := by
      rw [fastMod_spec]; exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hb] at hv
    exact hshort q hmem hv
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality

namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
/-- Short proof-producing square-and-reduce steps. These avoid normalizing a
power with an enormous exponent in the kernel. -/
theorem residue_even (n a e r s : ℕ) (h : (a:ZMod n)^e=(r:ZMod n))
    (hs : (r*r)%n=s) : (a:ZMod n)^(2*e)=(s:ZMod n) := by
  rw [Nat.mul_comm 2 e,pow_mul,h,pow_two,← Nat.cast_mul]
  simpa only [ZMod.natCast_mod] using congrArg (fun t : ℕ => (t:ZMod n)) hs

theorem residue_odd (n a e r s : ℕ) (h : (a:ZMod n)^e=(r:ZMod n))
    (hs : (r*r*a)%n=s) : (a:ZMod n)^(2*e+1)=(s:ZMod n) := by
  rw [pow_add,Nat.mul_comm 2 e,pow_mul,h,pow_one,pow_two,← Nat.cast_mul,← Nat.cast_mul]
  simpa only [ZMod.natCast_mod] using congrArg (fun t : ℕ => (t:ZMod n)) hs

theorem lucas_residue_certificate (n a : ℕ) (ps : List ℕ)
    (hfactor : ps.prod=n-1) (hprime : ∀ q ∈ ps, Nat.Prime q)
    (hpow : (a:ZMod n)^(n-1)=1)
    (hshort : ∀ q ∈ ps, (a:ZMod n)^((n-1)/q) ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (a:ZMod n) hpow
  intro q hq hdiv
  exact hshort q (prime_divisor_mem ps hprime q hq (by rwa [hfactor]))
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Primality
