import RequestProject.Parshin.FixedSExcess
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich

/-- Odd-prime LTE separates intrinsic multiplicity from exponent lifting.
The period d may be any positive period prime to q, not just the least period. -/
theorem period_lte (q d k : ℕ) (hq : q.Prime) (ho : Odd q)
    (hd : d  ≠  0) (hk : k  ≠  0) (hperiod : q  ∣  5^d-1)
    (hbase : ¬q  ∣  5) (hindex : ¬q  ∣  d) :
    padicValNat q (5^(d*k)-1)=padicValNat q (5^d-1)+padicValNat q (d*k) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hb : 1<5^d := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [ha,pow_succ]
    have : 0<5^a := pow_pos (by decide) _
    omega
  have hpow : ¬q  ∣  5^d := fun h => hbase (hq.dvd_of_dvd_pow h)
  have ht := padicValNat.pow_sub_pow ho hb hperiod hpow hk
  simp only [one_pow] at ht
  rw [pow_mul,ht,padicValNat.mul hd hk,padicValNat.eq_zero_of_not_dvd hindex,zero_add]

/-- The square criterion is an exact disjunction of the two multiplicities. -/
theorem square_criterion (q d k : ℕ) (hq : q.Prime) (ho : Odd q)
    (hd : d  ≠  0) (hk : k  ≠  0) (hperiod : q  ∣  5^d-1)
    (hbase : ¬q  ∣  5) (hindex : ¬q  ∣  d) :
    2 ≤ padicValNat q (5^(d*k)-1) ↔
      q  ∣  d*k  ∨  2 ≤ padicValNat q (5^d-1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hn : 5^d-1  ≠  0 := by
    have := FixedSExcess.five_pow_ge d hd
    omega
  have hp : 1 ≤ padicValNat q (5^d-1) := by
    apply (padicValNat_dvd_iff_le hn).mp
    simpa using hperiod
  have hv : q  ∣  d*k ↔ 1 ≤ padicValNat q (d*k) := by
    simpa using (padicValNat_dvd_iff_le (mul_ne_zero hd hk) (p:=q) (n:=1))
  rw [period_lte q d k hq ho hd hk hperiod hbase hindex,hv]
  omega

/-- Testing the complementary exponent q-1 detects intrinsic squares. -/
theorem wieferich_test (q d k : ℕ) (hq : q.Prime) (ho : Odd q)
    (hd : d  ≠  0) (hk : k  ≠  0) (hperiod : q  ∣  5^d-1)
    (hbase : ¬q  ∣  5) (hindex : ¬q  ∣  d) (hcomp : d*k=q-1) :
    padicValNat q (5^(q-1)-1)=padicValNat q (5^d-1) := by
  have hnot : ¬q  ∣  q-1 := by
    intro hh
    have htwo := hq.two_le
    have := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) hh
    omega
  have hv := period_lte q d k hq ho hd hk hperiod hbase hindex
  rw [hcomp,padicValNat.eq_zero_of_not_dvd hnot,add_zero] at hv
  exact hv

end ArithCoh.Parshin.OrderStrataWieferich
