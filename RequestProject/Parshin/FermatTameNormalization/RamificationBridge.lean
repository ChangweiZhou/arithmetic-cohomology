module
public import RequestProject.Parshin.FermatTameNormalization.Arithmetic
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

open IsDiscreteValuationRing

section PrincipalIdeal
variable {S : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

/-- Membership of a principal ideal in a power of the actual maximal ideal
is exactly the corresponding inequality for the normalized DVR valuation. -/
theorem span_le_maximalIdeal_pow_iff (x : S) (k : ℕ) :
    Ideal.span {x} ≤ IsLocalRing.maximalIdeal S ^ k ↔ (k : ℕ∞) ≤ addVal S x := by
  obtain ⟨τ, hτ⟩ := exists_irreducible S
  rw [hτ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, hτ.addVal_pow]

end PrincipalIdeal

section Bridge
variable (R S : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]

/-- The valuation of the image of a genuine uniformizer computes the actual
ideal-theoretic ramification index. No valuation scaling law is an input. -/
theorem addVal_algebraMap_uniformizer_eq_ramificationIdx (π : R)
    (hπ : Irreducible π) (himage : algebraMap R S π ≠ 0) :
    addVal S (algebraMap R S π) =
      (Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) : ℕ∞) := by
  have hfinite : addVal S (algebraMap R S π) ≠ ⊤ :=
    fun h => himage (addVal_eq_top_iff.mp h)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hmap : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) =
      Ideal.span {algebraMap R S π} := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have he : Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = k := by
    apply Ideal.ramificationIdx_spec
    · rw [hmap, span_le_maximalIdeal_pow_iff, ← hk]
    · rw [hmap, span_le_maximalIdeal_pow_iff, ← hk]
      norm_cast
      omega
  rw [he]
  exact hk.symm

variable [Module.IsTorsionFree R S]

theorem addVal_algebraMap_uniformizer (π : R) (hπ : Irreducible π) :
    addVal S (algebraMap R S π) =
      (Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) : ℕ∞) :=
  addVal_algebraMap_uniformizer_eq_ramificationIdx R S π hπ
    ((map_ne_zero_iff (algebraMap R S) (FaithfulSMul.algebraMap_injective R S)).mpr hπ.ne_zero)

/-- The actual ramification index is positive for a torsion-free local
extension of DVRs. -/
theorem ramificationIdx_pos_of_local [IsLocalHom (algebraMap R S)]
    (π : R) (hπ : Irreducible π) :
    0 < Ideal.ramificationIdx (algebraMap R S)
      (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) := by
  apply Nat.pos_of_ne_zero
  intro he
  have hv : addVal S (algebraMap R S π) = 0 := by
    rw [addVal_algebraMap_uniformizer R S π hπ, he]
    rfl
  exact hπ.not_isUnit
    (IsUnit.of_map (algebraMap R S) π (addVal_eq_zero_iff.mp hv))

/-- The actual root equation gives the valuation slope for the actual
ramification index of the two DVRs. -/
theorem kummer_ramification_slope (π a : R) (hπ : Irreducible π) (ha : IsUnit a)
    (n m : ℕ) (α : S) (hroot : α ^ n = algebraMap R S (a * π ^ m)) :
    n • addVal S α =
      m • (Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) : ℕ∞) := by
  calc
    n • addVal S α = addVal S (α ^ n) := (addVal_pow α n).symm
    _ = addVal S (algebraMap R S (a * π ^ m)) := congrArg (addVal S) hroot
    _ = m • (Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) : ℕ∞) := by
      rw [map_mul, map_pow, addVal_mul, addVal_pow,
        addVal_eq_zero_iff.mpr (ha.map (algebraMap R S)), zero_add,
        addVal_algebraMap_uniformizer R S π hπ]

/-- The reduced Kummer degree divides the actual ideal ramification index.
The conclusion is derived from the root equation, not supplied as a hypothesis. -/
theorem kummer_ramificationIdx_divisible (π a : R) (hπ : Irreducible π) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (α : S) (hα : α ≠ 0)
    (hroot : α ^ n = algebraMap R S (a * π ^ m)) :
    n / Nat.gcd n m ∣
      Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) := by
  have hfinite : addVal S α ≠ ⊤ := fun h => hα (addVal_eq_top_iff.mp h)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hs := kummer_ramification_slope R S π a hπ ha n m α hroot
  rw [← hk] at hs
  simp only [nsmul_eq_mul] at hs
  have hsNat : n * k =
      m * Ideal.ramificationIdx (algebraMap R S) (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) := by
    exact_mod_cast hs
  apply (contact_divisibility hn m _).mp
  rw [Nat.mul_comm _ m, ← hsNat]
  exact Nat.dvd_mul_right n k

end Bridge
end ArithCoh.Parshin.FermatTameNormalization
