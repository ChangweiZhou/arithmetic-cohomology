import GateACuspThetaLimit

/-!
UNVERIFIED functoriality of the actual adic theta correction/cusp section.
This constructs no evaluation map: an actual ring map preserving the ideals
of definition transports the literal partial products, and adic uniqueness
forces its correction value. Intended consumer is the concrete completed-node
map into the SAME completed-source valuation integers.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaCuspMap
open GateACuspThetaLimit
variable {A B : Type*} [CommRing A] [CommRing B]
variable (J : Ideal A) (L : Ideal B) (φ : A →+* B) (hφ : Ideal.map φ J ≤ L)

include hφ in
lemma map_mem_power {n : ℕ} {a : A} (ha : a ∈ J^n) : φ a ∈ L^n := by
  have h := Ideal.mem_map_of_mem φ ha
  rw [Ideal.map_pow] at h
  exact (pow_le_pow_left' hφ n) h

lemma map_partialCorrection (x y ρ : A) (M n : ℕ) :
    φ (partialCorrection x y ρ M n) =
      partialCorrection (φ x) (φ y) (φ ρ) M n := by
  simp only [partialCorrection, thetaFactor, map_prod, map_mul, map_sub, map_one, map_pow]

lemma map_thetaCorrection [IsAdicComplete J A] [IsAdicComplete L B]
    (x y ρ : A) (hρ : ρ ∈ J) {M : ℕ} (hM : 0 < M) :
    φ (thetaCorrection J x y ρ hρ hM) =
      thetaCorrection L (φ x) (φ y) (φ ρ)
        (hφ (Ideal.mem_map_of_mem φ hρ)) hM := by
  apply thetaCorrection_unique L (φ x) (φ y) (φ ρ)
    (hφ (Ideal.mem_map_of_mem φ hρ)) hM
  intro n
  have h := map_mem_power J L φ hφ (thetaCorrection_spec J x y ρ hρ hM n)
  rw [map_sub, map_partialCorrection] at h
  exact h

lemma map_cuspTheta [IsAdicComplete J A] [IsAdicComplete L B]
    (x y ρ : A) (hρ : ρ ∈ J) {M : ℕ} (hM : 0 < M) :
    φ (cuspTheta J x y ρ hρ hM) =
      cuspTheta L (φ x) (φ y) (φ ρ)
        (hφ (Ideal.mem_map_of_mem φ hρ)) hM := by
  unfold cuspTheta cuspPoly
  rw [map_mul, map_thetaCorrection J L φ hφ]
  simp only [map_mul, map_sub, map_pow, map_one]

end Iut.SourceFaithful.GateAFiniteThetaCuspMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaCuspMap.map_thetaCorrection
#print axioms Iut.SourceFaithful.GateAFiniteThetaCuspMap.map_cuspTheta
