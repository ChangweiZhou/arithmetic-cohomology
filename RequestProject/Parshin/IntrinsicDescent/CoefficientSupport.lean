import RequestProject.Parshin.IntrinsicDescent.UnitSupport
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.NatPrime
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.CoefficientSupport
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

def Bhom {R : Type*} [CommRing R] (v u : R) : R :=
  (13783175*v^4-79509600*v^2*u^2-4368681216*u^4)*
  (1649*v^6+73024*v^4*u^2-5136048*v^2*u^4+60466176*u^6)*
  (5035825*v^8-314015840*v^6*u^2+7264941568*v^4*u^4-73569669120*v^2*u^6+279595597824*u^8)

theorem actual_Bhom {K : Type*} [Field K] (v u : K) :
    Bhom v u=Squares.Bhom v u := rfl

theorem leading {R : Type*} [CommRing R] (v : R) :
    Bhom v 0=114456524795974375*v^18 := by unfold Bhom; ring

theorem constant {R : Type*} [CommRing R] (u : R) :
    Bhom 0 u= -73857259395981483140588765184*u^18 := by unfold Bhom; ring

theorem reduce_integer (p u v : ℕ) :
    ((Bhom (v:ℤ) (u:ℤ):ℤ):ZMod p)=Bhom (v:ZMod p) (u:ZMod p) := by
  unfold Bhom
  push_cast
  rfl

private theorem leading_primes (p : ℕ) (hp : Nat.Prime p)
    (hd : p ∣ 114456524795974375) : p ∈ UnitSupport.fixed := by
  have hfac : ([5,5,5,5,7,17,17,17,17,17,41,41,97,113]:List ℕ).prod=114456524795974375 := by decide +kernel
  have hmem := Primality.prime_divisor_mem [5,5,5,5,7,17,17,17,17,17,41,41,97,113]
    (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    p hp (by rwa [hfac])
  simpa [UnitSupport.fixed] using hmem

private theorem constant_primes (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p)
    (hd : p ∣ 73857259395981483140588765184) : p ∈ UnitSupport.fixed := by
  have hfac : (73857259395981483140588765184:ℕ)=2^32*3^30*17^4 := by decide +kernel
  rw [hfac] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have hh := (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h); rcases hh with h|h <;> omega
    · have hh := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h); rcases hh with h|h <;> omega
  · have hh := (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp (hp.dvd_of_dvd_pow h)
    rcases hh with h|h
    · exact (hp.ne_one h).elim
    · simp [UnitSupport.fixed,h]

/-- A prime lost by restricting to the unit-source locus divides an actual
leading or constant coefficient, so belongs to the displayed FIXED set. -/
theorem nonunit_contact_fixed (p u v : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p)
    (hcoprime : Nat.Coprime u v) (hB : p ∣ (Bhom (v:ℤ) (u:ℤ)).natAbs)
    (hnonunit : p ∣ u ∨ p ∣ v) : p ∈ UnitSupport.fixed := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hz : Bhom (v:ZMod p) (u:ZMod p)=0 := by
    exact (reduce_integer p u v).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hB))
  rcases hnonunit with hu|hv
  · have hv : (v:ZMod p) ≠ 0 := by
      intro hh
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcoprime hu ((ZMod.natCast_eq_zero_iff _ _).mp hh))
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hu,leading] at hz
    have hc := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hv)
    exact leading_primes p hp ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  · have hu : (u:ZMod p) ≠ 0 := by
      intro hh
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcoprime ((ZMod.natCast_eq_zero_iff _ _).mp hh) hv)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hv,constant] at hz
    have hc := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hu)
    have hh : ((73857259395981483140588765184:ℕ):ZMod p)=0 := by simpa using neg_eq_zero.mp hc
    exact constant_primes p hp h5 ((ZMod.natCast_eq_zero_iff _ _).mp hh)

theorem actual_support_loss (u v delta : ℕ) (hcoprime : Nat.Coprime u v) :
    Support.contactPrimes (Bhom (v:ℤ) (u:ℤ)).natAbs delta \
      UnitSupport.primes (Bhom (v:ℤ) (u:ℤ)).natAbs u v delta ⊆ UnitSupport.fixed := by
  intro p hp
  obtain ⟨hcontact,hunit⟩ := Finset.mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hcontact).1
  have h5 := (Finset.mem_filter.mp hcontact).2.1
  have hB := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hcontact).1).2.1
  apply nonunit_contact_fixed p u v hprime h5 hcoprime hB
  by_cases hu : u%p=0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hu)
  · right
    have hv : v%p=0 := by
      by_contra hh
      exact hunit (Finset.mem_filter.mpr ⟨hcontact,hu,hh⟩)
    exact Nat.dvd_of_mod_eq_zero hv
end ArithCoh.Parshin.IntrinsicDescent.CoefficientSupport
