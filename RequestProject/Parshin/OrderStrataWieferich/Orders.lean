import RequestProject.Parshin.OrderStrataWieferich.Valuations
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.OrderStrataWieferich

/-- Actual residue-field order supplies both periods used in the LTE ledger. -/
theorem order_periods (q N : ℕ) (hq : q.Prime) (h5 : ¬q  ∣  5)
    (hN : q  ∣  5^N-1) :
    orderOf (5:ZMod q)  ∣  N  ∧  orderOf (5:ZMod q)  ∣  q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hz : (5:ZMod q)  ≠  0 := fun h => h5 ((ZMod.natCast_eq_zero_iff 5 q).mp h)
  refine ⟨orderOf_dvd_iff_pow_eq_one.mpr ?_, ZMod.orderOf_dvd_card_sub_one hz⟩
  have hh := (ZMod.natCast_eq_zero_iff (5^N-1) q).mpr hN
  rw [Nat.cast_sub (Nat.one_le_pow N 5 (by decide)),Nat.cast_pow,Nat.cast_one] at hh
  exact sub_eq_zero.mp hh

/-- No choice of a period is assumed: the actual multiplicative order gives the
intrinsic-plus-index valuation identity. -/
theorem order_lte (q N : ℕ) (hq : q.Prime) (ho : Odd q)
    (h5 : ¬q  ∣  5) (hN : N ≠ 0) (hdiv : q  ∣  5^N-1) :
    padicValNat q (5^N-1)=
      padicValNat q (5^(orderOf (5:ZMod q))-1)+padicValNat q N := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨hdN,hdq⟩ := order_periods q N hq h5 hdiv
  let d := orderOf (5:ZMod q)
  have hd : d  ≠  0 := by intro hh; rw [show orderOf (5:ZMod q)=0 from hh] at hdN; exact hN (by simpa using hdN)
  have hindex : ¬q  ∣  d := by
    intro hh
    have htwo := hq.two_le
    have hc := dvd_trans hh hdq
    have := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) hc
    omega
  have hperiod : q  ∣  5^d-1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub (Nat.one_le_pow d 5 (by decide)),Nat.cast_pow,Nat.cast_one]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one (5:ZMod q))
  obtain ⟨k,hk⟩ := hdN
  have hk0 : k ≠ 0 := by intro hh; simp [hh] at hk; contradiction
  rw [hk]
  exact period_lte q d k hq ho hd hk0 hperiod h5 hindex
end ArithCoh.Parshin.OrderStrataWieferich
