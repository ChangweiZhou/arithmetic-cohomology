import RequestProject.Parshin.OrderStrataWieferich.Actual
import RequestProject.Parshin.MovingPrime.RadicalLadder
import Mathlib.NumberTheory.Divisors
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich
open scoped BigOperators
open CompactPlucker

/-- The missing Bang--Zsigmondy producer is an explicit ordinary argument.
It asserts primes of prescribed order, not any radical estimate. -/
def PrimitiveOrderInput : Prop :=   ∀  d:ℕ, 3  ≤  d   →   ∃q:ℕ,
  q.Prime   ∧   q∉exceptionalPrimes   ∧   orderOf (5:ZMod q)=d   ∧   d+1  ≤  q

/-- Divisor pairing is proved internally. -/
theorem divisor_log_pairing (N : ℕ) (hN : N  ≠  0) :
    2*(  ∑  d  ∈  N.divisors, Real.log (d:ℝ))=(N.divisors.card:ℝ)*Real.log (N:ℝ) := by
  have he : (  ∑  d  ∈  N.divisors, (Real.log (d:ℝ)+Real.log ((N/d:ℕ):ℝ)))=
      (N.divisors.card:ℝ)*Real.log (N:ℝ) := by
    calc
      _ =   ∑  d  ∈  N.divisors, Real.log (N:ℝ) := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hdvd,_⟩ := Nat.mem_divisors.mp hd
        have hd0 : d  ≠  0 := by intro hh; rw [hh] at hdvd; exact hN (by simpa using hdvd)
        have hk0 : N/d  ≠  0 := by
          intro hh
          have := Nat.mul_div_cancel' hdvd
          rw [hh,mul_zero] at this
          exact hN this.symm
        rw [←Real.log_mul (by exact_mod_cast hd0) (by exact_mod_cast hk0),←Nat.cast_mul,
          Nat.mul_div_cancel' hdvd]
      _ = _ := by simp
  rw [Finset.sum_add_distrib] at he
  have hpair := Nat.sum_div_divisors N (fun d => Real.log (d:ℝ))
  rw [hpair] at he
  linarith

/-- A prescribed-order producer forces distinct primes for every divisor >=3. -/
theorem primitive_divisor_sum (input : PrimitiveOrderInput) (N : ℕ) (hN:N  ≠  0) :
    2*(  ∑  d  ∈  N.divisors.filter (fun d => 3  ≤  d), Real.log (d:ℝ))  ≤  weightedRadical N := by
  classical
  let s := N.divisors.filter (fun d => 3  ≤  d)
  have hex :  ∀ d:ℕ, ∃q:ℕ, 3 ≤ d  →  q.Prime  ∧  q∉exceptionalPrimes  ∧ 
      orderOf (5:ZMod q)=d  ∧  d+1 ≤ q := by
    intro d
    by_cases h3 : 3 ≤ d
    · obtain ⟨q,hq⟩ := input d h3
      exact ⟨q,fun _ => hq⟩
    · exact ⟨2,fun hd => False.elim (h3 hd)⟩
  let Q : ℕ → ℕ := fun d => (hex d).choose
  have hQ :  ∀ d ∈ s, (Q d).Prime  ∧  Q d∉exceptionalPrimes  ∧ 
      orderOf (5:ZMod (Q d))=d  ∧  d+1 ≤ Q d := by
    intro d hd
    exact (hex d).choose_spec (Finset.mem_filter.mp hd).2
  have hinj : Set.InjOn Q (s:Set ℕ) := by
    intro d hd e he hde
    have ha := (hQ d hd).2.2.1
    have hb := (hQ e he).2.2.1
    rw [hde] at ha
    exact ha.symm.trans hb
  let f : ℕ  →  ℝ := fun q => if q  ∈  exceptionalPrimes then 0 else Real.log (q:ℝ)
  have hsub : s.image Q   ⊆   (5^N-1).factorization.support := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp,hs,ho,hsize⟩ := hQ d hd
    have hdN := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hz : (5:ZMod (Q d))^N=1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [ho]; exact hdN
    apply hp.mem_primeFactors
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (Nat.one_le_pow N 5 (by decide)),Nat.cast_pow,Nat.cast_one]
      change (5:ZMod (Q d))^N-1=0
      exact sub_eq_zero.mpr hz
    · have := FixedSExcess.five_pow_ge N hN; omega
  have hsum : (  ∑  d  ∈  s, f (Q d))  ≤  radicalLog (5^N-1) := by
    rw [←Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
  have hl : (  ∑  d  ∈  s, Real.log (d:ℝ))  ≤    ∑  d  ∈  s, f (Q d) := by
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨hp,hs,ho,hsize⟩ := hQ d hd
    dsimp [f]; rw [if_neg hs]
    apply Real.log_le_log
    · exact_mod_cast (by have := (Finset.mem_filter.mp hd).2; omega : 0<d)
    · exact_mod_cast (by omega : d  ≤  Q d)
  have hw := first_factor_le N
  change 2*(  ∑  d  ∈  s, Real.log (d:ℝ))  ≤  weightedRadical N
  linarith
/-- Theorem A, conditional only on the missing prescribed-order producer. -/
theorem divisor_sensitive_bound (input : PrimitiveOrderInput) (N : ℕ) (hN:N  ≠  0) :
    (N.divisors.card:ℝ)*Real.log (N:ℝ)-2*Real.log 2  ≤  weightedRadical N := by
  have he : (  ∑  d  ∈  N.divisors, Real.log (d:ℝ))=
      (  ∑  d  ∈  N.divisors.filter (fun d => 3  ≤  d), Real.log (d:ℝ))+
      if 2  ∈  N.divisors then Real.log 2 else 0 := by
    rw [Finset.sum_filter]
    have ht : (  ∑  d  ∈  N.divisors, Real.log (d:ℝ))=
          ∑  d  ∈  N.divisors, ((if 3  ≤  d then Real.log (d:ℝ) else 0)+
          if d=2 then Real.log 2 else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d  ≠  0 := by
        intro hh
        have hv := (Nat.mem_divisors.mp hd).1
        rw [hh] at hv
        exact hN (by simpa using hv)
      by_cases h3 : 3  ≤  d
      · have h2 : d  ≠  2 := by omega
        simp only [if_pos h3,if_neg h2,add_zero]
      · have hsmall : d=1   ∨   d=2 := by omega
        rcases hsmall with rfl | rfl <;> norm_num
    rw [ht,Finset.sum_add_distrib]
    congr 1
    simp
  have hp := divisor_log_pairing N hN
  have hb := primitive_divisor_sum input N hN
  have hl : 0  ≤  Real.log 2 := Real.log_nonneg (by norm_num)
  split_ifs at he <;> linarith
end ArithCoh.Parshin.OrderStrataWieferich
