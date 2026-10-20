import ActualNativeLogCompletionMarking
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.FieldTheory.Finite.Basic

/-!
The ordinary local finite residue-field argument: an actual norm-one unit
has a prime-to-residue-characteristic power in the principal units.
No unit is identified with a principal unit, and no logarithm is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.ActualNativeUnramifiedLogReduction

open Filter Topology

/-- Qualitative norm comparison along a continuous field embedding; no
identification of the two numerical norm normalizations. -/
theorem norm_lt_one_map {k E : Type*} [NormedField k] [NormedField E]
    (f : k →+* E) (hf : Continuous f) {a : k} (ha : ‖a‖ < 1) : ‖f a‖ < 1 := by
  rw [Iut.norm_lt_one_iff_tendsto_pow] at ha ⊢
  have h := (hf.tendsto 0).comp ha
  rw [map_zero] at h
  exact h.congr (fun n => map_pow f a n)

/-- A norm-one embedded actual unit comes from a norm-one source unit. -/
theorem norm_one_of_map_norm_one {k E : Type*} [NormedField k] [NormedField E]
    (f : k →+* E) (hf : Continuous f) {a : k} (ha : ‖f a‖ = 1) : ‖a‖ = 1 := by
  rcases lt_trichotomy ‖a‖ 1 with h | h | h
  · exact False.elim ((norm_lt_one_map f hf h).ne ha)
  · exact h
  · have hi : ‖a⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (lt_trans zero_lt_one h)).mpr h
    have he := norm_lt_one_map f hf hi
    rw [map_inv₀, norm_inv, ha, inv_one] at he
    exact False.elim (lt_irrefl _ he)

section Residue
variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
open scoped Valued
open Valued.integer
variable [ProperSpace k]

/-- Finite residue units reduce a genuine unit by a prime-to-p exponent. -/
theorem exists_primeTo_principal_power {p : ℕ} (hp : p.Prime)
    (hpk : ‖(p : k)‖ < 1) (a : k) (ha : ‖a‖ = 1) :
    ∃ m : ℕ, ¬ p ∣ m ∧ ‖a ^ m - 1‖ < 1 := by
  let R := (Valued.v : Valuation k (WithZero (Multiplicative ℤ))).integer
  let κ := IsLocalRing.ResidueField R
  letI : Finite κ :=
    (properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := k) (Γ₀ := WithZero (Multiplicative ℤ))).mp (inferInstance : ProperSpace k) |>.2.2
  letI : Fintype κ := Fintype.ofFinite κ
  have hpR : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.mem_maximalIdeal (p : R)).mpr
    change ¬ IsUnit (p : R)
    apply (Valuation.Integer.not_isUnit_iff_valuation_lt_one
      (v := (Valued.v : Valuation k (WithZero (Multiplicative ℤ))))).mpr
    exact Valued.toNormedField.norm_lt_one_iff.mp hpk
  have hpκ : (p : κ) = 0 := by
    rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]
    exact hpR
  letI : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).mpr hpκ
  let ar : R := ⟨a, Valued.toNormedField.norm_le_one_iff.mp ha.le⟩
  have har : IsLocalRing.residue R ar ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rw [← Valued.toNormedField.norm_lt_one_iff]
    simp only [ar, ha, lt_self_iff_false, not_false_eq_true]
  let m := Fintype.card κ - 1
  have hmκ : (m : κ) ≠ 0 := by
    have hc : (Fintype.card κ : κ) = 0 := Nat.cast_card_eq_zero κ
    dsimp [m]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), hc, Nat.cast_one]
    simpa only [zero_sub] using (neg_ne_zero.mpr (one_ne_zero : (1 : κ) ≠ 0))
  refine ⟨m, (CharP.cast_eq_zero_iff κ p m).not.mp hmκ, ?_⟩
  have hr : IsLocalRing.residue R (ar ^ m - 1) = 0 := by
    rw [map_sub, map_pow, map_one, FiniteField.pow_card_sub_one_eq_one _ har, sub_self]
  have hn : ar ^ m - 1 ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.residue_eq_zero_iff _).mp hr
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hn
  have hv := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hn
  exact Valued.toNormedField.norm_lt_one_iff.mpr hv

end Residue
end Iut.SourceFaithful.ActualNativeUnramifiedLogReduction
