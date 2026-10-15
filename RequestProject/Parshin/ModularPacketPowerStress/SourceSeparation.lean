import RequestProject.Parshin.ModularPacketPowerStress.Supports
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Supports

theorem source_no_common_prime (u v : ℕ) (delta : ℤ) (p : ℕ)
    (hcop : Nat.Coprime u v) (hdelta : delta=(v:ℤ)^4-432*(u:ℤ)^4)
    (hp : Nat.Prime p) (hfixed : p ∉ fixed)
    (hv : p ∣ v) (hd : p ∣ delta.natAbs) : False := by
  have hvZ : (p:ℤ) ∣ (v:ℤ)^4 := dvd_pow (Int.natCast_dvd_natCast.mpr hv) (by norm_num)
  have hdZ : (p:ℤ) ∣ delta := Int.natCast_dvd.mpr hd
  have hmulZ : (p:ℤ) ∣ 432*(u:ℤ)^4 := by
    have hh := dvd_sub hvZ hdZ
    rw [hdelta] at hh
    convert hh using 1 <;> ring
  have hmul : p ∣ 432*u^4 := by exact_mod_cast hmulZ
  rcases hp.dvd_mul.mp hmul with h432|hu
  · have hh : p ∣ 2^4*3^3 := by norm_num at h432 ⊢; exact h432
    have hcases : p=2 ∨ p=3 := by
      rcases hp.dvd_mul.mp hh with h2|h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3))
    rcases hcases with rfl|rfl <;> exact hfixed (by simp [fixed])
  · have h1 := Nat.dvd_gcd (hp.dvd_of_dvd_pow hu) hv
    rw [hcop] at h1
    exact hp.not_dvd_one h1

theorem actual_cusp_denominator_disjoint (u v : ℕ) (delta : ℤ)
    (hcop : Nat.Coprime u v) (hdelta : delta=(v:ℤ)^4-432*(u:ℤ)^4) :
    Disjoint (oddCusp delta.natAbs) (oddDenominator v) := by
  apply Finset.disjoint_left.mpr
  intro p hp hv
  have ha := Finset.mem_filter.mp hp
  have hb := Finset.mem_filter.mp hv
  have hprime := Nat.mem_primeFactors.mp ha.1
  exact source_no_common_prime u v delta p hcop hdelta hprime.1 ha.2.1
    (Nat.mem_primeFactors.mp hb.1).2.1 hprime.2.1
end ArithCoh.Parshin.ModularPacketPowerStress.Supports
