import RequestProject.Parshin.OrderStrataWieferich.Bound
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich

/-- B3 for actual divisibility, not an assumed valuation comparison. -/
theorem actual_square_criterion (q N : ℕ) (hq : q.Prime) (ho : Odd q)
    (h5 : ¬q  ∣  5) (hN : N ≠ 0) (hdiv : q  ∣  5^N-1) :
    q^2  ∣  5^N-1 ↔ q  ∣  N  ∨  q^2  ∣  5^(q-1)-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨hdN,hdq⟩ := order_periods q N hq h5 hdiv
  let d := orderOf (5:ZMod q)
  have hd : d ≠ 0 := by
    intro hh
    rw [show orderOf (5:ZMod q)=0 from hh] at hdN
    exact hN (by simpa using hdN)
  have htwo := hq.two_le
  have hindex : ¬q  ∣  d := by
    intro hh
    have hc := dvd_trans hh hdq
    have := Nat.le_of_dvd (by omega : 0<q-1) hc
    omega
  have hperiod : q  ∣  5^d-1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub (Nat.one_le_pow d 5 (by decide)),Nat.cast_pow,Nat.cast_one]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one (5:ZMod q))
  obtain ⟨k,hk⟩ := hdN
  obtain ⟨l,hl⟩ := hdq
  have hk0 : k ≠ 0 := by intro hh; simp [hh] at hk; contradiction
  have hl0 : l ≠ 0 := by intro hh; simp [hh] at hl; omega
  have hc := square_criterion q d k hq ho hd hk0 hperiod h5 hindex
  have hw := wieferich_test q d l hq ho hd hl0 hperiod h5 hindex hl.symm
  have hn0 : 5^N-1 ≠ 0 := by have := FixedSExcess.five_pow_ge N hN; omega
  have hq0 : 5^(q-1)-1 ≠ 0 := by
    have := FixedSExcess.five_pow_ge (q-1) (by omega); omega
  rw [padicValNat_dvd_iff_le hn0,padicValNat_dvd_iff_le hq0,hw]
  have hk' : N=d*k := hk
  rw [←hk'] at hc
  exact hc

/-- A saving in actual intrinsic excess gives a uniform bound for actual radicals. -/
theorem actual_saving_to_radical (eps C : ℝ)
    (hsave :  ∀ N:ℕ, N ≠ 0  →  intrinsicExcess N ≤ (1-eps)*(N:ℝ)*Real.log 5+C) :
     ∀ N:ℕ, N ≠ 0  → 
      2*eps*(N:ℝ)*Real.log 5-4*Real.log (N:ℝ)-2*Real.log 15-2*C ≤ 
        CompactPlucker.weightedRadical N := by
  intro N hN
  exact saving_to_radical (N:ℝ) _ _ eps C (explicit_radical_bound N hN) (hsave N hN)
end ArithCoh.Parshin.OrderStrataWieferich
