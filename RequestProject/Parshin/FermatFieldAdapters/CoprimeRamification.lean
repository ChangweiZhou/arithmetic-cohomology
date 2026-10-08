module

public import RequestProject.Parshin.FermatTameNormalization.RamificationBridge
public import RequestProject.Parshin.FermatTameNormalization.DegreeBound

/-! Coprime contact forces total ramification in an actual root-generated
field, using the actual DVR ideal ramification index. The inputs describe a
finite local extension of DVRs and its compatible fraction fields. No
ramification or field-degree bound, index, or discriminant value is assumed.
The theorem concerns the specified root-generated field, not the full
possibly reducible Kummer fibre algebra. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatFieldAdapters

open IsDiscreteValuationRing
open ArithCoh.Parshin.FermatTameNormalization

variable {R S K L : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
  [Module.Finite R S] [Module.IsTorsionFree R S] [IsLocalHom (algebraMap R S)]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R S L] [IsScalarTower R K L]

/-- Actual coprime Kummer contact determines the ideal ramification index,
the generated field degree, and the normalized DVR root valuation. -/
theorem coprime_kummer_invariants (pi a : R) (hpi : Irreducible pi) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (hcoprime : Nat.Coprime n m) (alpha : S)
    (hroot : alpha ^ n = algebraMap R S (a * pi ^ m))
    (hgen : IntermediateField.adjoin K {algebraMap S L alpha} = ⊤) :
    Ideal.ramificationIdx (algebraMap R S)
        (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = n ∧
      Module.finrank K L = n ∧ addVal S alpha = (m : ℕ∞) := by
  letI : NoZeroSMulDivisors R S :=
    ⟨fun {c x} h => (Module.isTorsionFree_iff_smul_eq_zero.mp
      (inferInstance : Module.IsTorsionFree R S)) c x h⟩
  have hinj : Function.Injective (algebraMap R S) :=
    FaithfulSMul.algebraMap_injective R S
  have hrhs : algebraMap R S (a * pi ^ m) ≠ 0 := by
    apply (map_ne_zero_iff (algebraMap R S) hinj).mpr
    exact mul_ne_zero ha.ne_zero (pow_ne_zero _ hpi.ne_zero)
  have halpha : alpha ≠ 0 := by
    intro hz
    apply hrhs
    rw [← hroot, hz, zero_pow hn.ne']
  have hrootL : (algebraMap S L alpha) ^ n =
      algebraMap K L (algebraMap R K (a * pi ^ m)) := by
    rw [← map_pow, hroot, ← IsScalarTower.algebraMap_apply R S L,
      ← IsScalarTower.algebraMap_apply R K L]
  have hdegree : Module.finrank K L ≤ n := by
    have h := kummer_root_field_degree hn (algebraMap R K (a * pi ^ m))
      (algebraMap S L alpha) hrootL
    change Module.finrank K (IntermediateField.adjoin K {algebraMap S L alpha}) ≤ n at h
    rw [hgen, IntermediateField.finrank_top'] at h
    exact h
  have hdiv := kummer_ramificationIdx_divisible R S pi a hpi ha n m hn alpha halpha hroot
  have hndiv : n ∣ Ideal.ramificationIdx (algebraMap R S)
      (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) := by
    simpa only [hcoprime.gcd_eq_one, Nat.div_one] using hdiv
  have hepos := ramificationIdx_pos_of_local R S pi hpi
  have hnle := Nat.le_of_dvd hepos hndiv
  have hupper : Ideal.ramificationIdx (algebraMap R S)
      (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) ≤ Module.finrank K L :=
    Ideal.ramificationIdx_le_finrank S K L
      (p := IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S)
  have he : Ideal.ramificationIdx (algebraMap R S)
      (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = n :=
    Nat.le_antisymm (hupper.trans hdegree) hnle
  have hd : Module.finrank K L = n := Nat.le_antisymm hdegree (hnle.trans hupper)
  have hfinite : addVal S alpha ≠ ⊤ := fun h => halpha (addVal_eq_top_iff.mp h)
  obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hs := kummer_ramification_slope R S pi a hpi ha n m alpha hroot
  rw [he, ← hv] at hs
  simp only [nsmul_eq_mul] at hs
  have hsNat : n * v = m * n := by exact_mod_cast hs
  have hvNat : v = m := Nat.eq_of_mul_eq_mul_left hn (by simpa only [Nat.mul_comm] using hsNat)
  refine ⟨he, hd, ?_⟩
  rw [← hv, hvNat]

/-- The actual ramification index, with no ramification-index premise. -/
theorem coprime_kummer_ramificationIdx (pi a : R) (hpi : Irreducible pi) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (hcoprime : Nat.Coprime n m) (alpha : S)
    (hroot : alpha ^ n = algebraMap R S (a * pi ^ m))
    (hgen : IntermediateField.adjoin K {algebraMap S L alpha} = ⊤) :
    Ideal.ramificationIdx (algebraMap R S)
      (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = n :=
  (coprime_kummer_invariants pi a hpi ha n m hn hcoprime alpha hroot hgen).1

/-- The actual root-generated field degree is derived to equal `n`. -/
theorem coprime_kummer_field_finrank (pi a : R) (hpi : Irreducible pi) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (hcoprime : Nat.Coprime n m) (alpha : S)
    (hroot : alpha ^ n = algebraMap R S (a * pi ^ m))
    (hgen : IntermediateField.adjoin K {algebraMap S L alpha} = ⊤) :
    Module.finrank K L = n :=
  (coprime_kummer_invariants pi a hpi ha n m hn hcoprime alpha hroot hgen).2.1

/-- The root valuation comes from the proved ramification index and the
actual root-equation valuation slope. -/
theorem coprime_kummer_root_addVal (pi a : R) (hpi : Irreducible pi) (ha : IsUnit a)
    (n m : ℕ) (hn : 0 < n) (hcoprime : Nat.Coprime n m) (alpha : S)
    (hroot : alpha ^ n = algebraMap R S (a * pi ^ m))
    (hgen : IntermediateField.adjoin K {algebraMap S L alpha} = ⊤) :
    addVal S alpha = (m : ℕ∞) :=
  (coprime_kummer_invariants pi a hpi ha n m hn hcoprime alpha hroot hgen).2.2

end ArithCoh.Parshin.FermatFieldAdapters
