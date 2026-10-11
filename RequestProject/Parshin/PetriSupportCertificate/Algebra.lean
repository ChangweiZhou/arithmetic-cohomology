import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriSupportCertificate
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
/-- An actual point annihilating the ideal but not the boundary rules out
all boundary-power certificates, including radical membership. -/
theorem no_power_certificate [Nontrivial S] (φ : R →+* S) (I : Ideal R)
    (hI : ∀ x ∈ I, φ x = 0) (b : R) (hb : IsUnit (φ b)) (n : ℕ) :
    b^n ∉ I := by
  intro h
  have hz := hI _ h
  rw [map_pow] at hz
  exact (hb.pow n).ne_zero hz

theorem no_radical_certificate [Nontrivial S] (φ : R →+* S) (I : Ideal R)
    (hI : ∀ x ∈ I, φ x = 0) (b : R) (hb : IsUnit (φ b)) : b ∉ I.radical := by
  rintro ⟨n, hn⟩
  exact no_power_certificate φ I hI b hb n hn

theorem finite_exponent_iff (I : Ideal R) (b : R) :
    b ∈ I.radical ↔ ∃ n : ℕ, b^n ∈ I := Ideal.mem_radical_iff

/-- A certificate retains every cleared denominator as an actual factor. -/
theorem certificate_common_divisor {ι : Type*} (s : Finset ι)
    (m c : ι → R) (b q : R) (n : ℕ)
    (hq : ∀ i ∈ s, q ∣ m i) (h : b^n = ∑ i ∈ s, c i * m i) : q ∣ b^n := by
  rw [h]
  exact Finset.dvd_sum (fun i hi => dvd_mul_of_dvd_right (hq i hi) (c i))

variable [IsDomain R] [IsDiscreteValuationRing R]
theorem certificate_contact_bound {ι : Type*} (s : Finset ι)
    (m c : ι → R) (b q : R) (n : ℕ)
    (hq : ∀ i ∈ s, q ∣ m i) (h : b^n = ∑ i ∈ s, c i * m i) :
    IsDiscreteValuationRing.addVal R q ≤ n • IsDiscreteValuationRing.addVal R b := by
  rw [← IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_le_iff_dvd]
  exact certificate_common_divisor s m c b q n hq h

theorem vertical_certificate_contact_bound {ι : Type*} (s : Finset ι)
    (m c : ι → R) (b M q : R) (n k : ℕ)
    (hq : ∀ i ∈ s, q ∣ m i)
    (h : M^k*b^n = ∑ i ∈ s, c i*m i) :
    IsDiscreteValuationRing.addVal R q ≤
      k • IsDiscreteValuationRing.addVal R M +
        n • IsDiscreteValuationRing.addVal R b := by
  rw [← IsDiscreteValuationRing.addVal_pow, ← IsDiscreteValuationRing.addVal_pow,
    ← IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_le_iff_dvd]
  rw [h]
  exact Finset.dvd_sum (fun i hi => dvd_mul_of_dvd_right (hq i hi) (c i))
end ArithCoh.Parshin.PetriSupportCertificate
