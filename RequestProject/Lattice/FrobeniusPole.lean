module

public import Mathlib

/-!
# A local simple-pole calculation for the normalized Frobenius derivative (D.22)

Let `R` be a DVR with uniformizer `ϖ`, residue field of cardinality `q > 1`, and `φ : R → R` a ring
endomorphism fixing `ϖ` and reducing to the `q`-power Frobenius, i.e. `ϖ ∣ φ(z) - z^q` for all `z`.
Put `δ(z) = (φ(z) - z^q)/ϖ`. For a unit `z`, `δ(z)/z ∈ R`; for `z ≠ 0` of positive valuation,
`v(δ(z)/z) = -1`, which we express as `ϖ δ(z) ~ z` (associated elements), together with
`z ∤ δ(z)`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The normalized Frobenius derivative `δ(z) = (φ(z) - z^q)/ϖ`, where `q = #(R/𝔪)` and
`hφ` expresses that `φ` reduces to the `q`-power Frobenius. -/
def frobDelta (ϖ : R) (φ : R →+* R)
    (hφ : ∀ z : R, ϖ ∣ φ z - z ^ Nat.card (IsLocalRing.ResidueField R)) (z : R) : R :=
  Classical.choose (hφ z)

lemma frobDelta_spec (ϖ : R) (φ : R →+* R)
    (hφ : ∀ z : R, ϖ ∣ φ z - z ^ Nat.card (IsLocalRing.ResidueField R)) (z : R) :
    ϖ * frobDelta ϖ φ hφ z = φ z - z ^ Nat.card (IsLocalRing.ResidueField R) :=
  (Classical.choose_spec (hφ z)).symm

/-- **D.22 (unit case).** If `z` is a unit then `δ(z)/z ∈ R`. -/
theorem frobDelta_div_of_isUnit (ϖ : R) (φ : R →+* R)
    (hφ : ∀ z : R, ϖ ∣ φ z - z ^ Nat.card (IsLocalRing.ResidueField R)) {z : R}
    (hz : IsUnit z) : z ∣ frobDelta ϖ φ hφ z :=
  hz.dvd

/-- **D.22 (simple pole).** If `ϖ` is a uniformizer fixed by `φ`, the residue field has `q > 1`
elements, and `z ≠ 0` has positive valuation, then `ϖ δ(z)` is associated to `z`, i.e.
`v(δ(z)/z) = -1`; in particular `δ(z)/z ∉ R`. -/
theorem frobDelta_pole {ϖ : R} (hϖ : Irreducible ϖ) (φ : R →+* R) (hφϖ : φ ϖ = ϖ)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R))
    (hφ : ∀ z : R, ϖ ∣ φ z - z ^ Nat.card (IsLocalRing.ResidueField R)) {z : R}
    (hz : z ≠ 0) (hzu : ¬ IsUnit z) :
    Associated (ϖ * frobDelta ϖ φ hφ z) z ∧ ¬ z ∣ frobDelta ϖ φ hφ z := by
  set q := Nat.card (IsLocalRing.ResidueField R) with hqdef
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hϖ
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (by simp) hzu
    · exact h
  -- the bracket `φ(u) - ϖ^{m(q-1)} u^q` is a unit
  set w := φ u - ϖ ^ (m * (q - 1)) * (u : R) ^ q with hw
  have hφu : IsUnit (φ u) := (u.isUnit).map φ
  have hsmall : ¬ IsUnit (ϖ ^ (m * (q - 1)) * (u : R) ^ q) := by
    intro h
    have h1 : IsUnit (ϖ ^ (m * (q - 1))) := isUnit_of_mul_isUnit_left h
    have hpos : m * (q - 1) ≠ 0 := Nat.mul_ne_zero hm.ne' (by omega)
    exact hϖ.not_isUnit ((isUnit_pow_iff hpos).1 h1)
  have hwu : IsUnit w := by
    have : IsUnit (w + ϖ ^ (m * (q - 1)) * (u : R) ^ q) := by rw [hw, sub_add_cancel]; exact hφu
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add this with h | h
    · exact h
    · exact absurd h hsmall
  -- the key identity `φ(z) - z^q = z · u⁻¹ w`
  have hkey : ϖ * frobDelta ϖ φ hφ ((u : R) * ϖ ^ m) = ((u : R) * ϖ ^ m) * ((↑u⁻¹ : R) * w) := by
    rw [frobDelta_spec, map_mul, map_pow, hφϖ, hw]
    have hq1 : q = (q - 1) + 1 := by omega
    have hpow : (ϖ ^ m) ^ q = ϖ ^ m * ϖ ^ (m * (q - 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1
      conv_lhs => rw [hq1]
      ring
    rw [mul_pow, hpow]
    have hinv : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
    linear_combination (-(ϖ ^ m * (φ ↑u - ϖ ^ (m * (q - 1)) * ↑u ^ q))) * hinv
  have hassoc : Associated (ϖ * frobDelta ϖ φ hφ ((u : R) * ϖ ^ m)) ((u : R) * ϖ ^ m) := by
    rw [hkey]
    exact (associated_mul_unit_right _ _ ((Units.isUnit u⁻¹).mul hwu)).symm
  refine ⟨hassoc, fun hdvd => ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨v, hv⟩ := hassoc.symm
  -- `z · v = ϖ δ = ϖ z c`, so `v = ϖ c`, contradicting that `ϖ` is not a unit
  rw [hc] at hv
  have hz' : (u : R) * ϖ ^ m ≠ 0 := hz
  have : (v : R) = ϖ * c := by
    apply mul_left_cancel₀ hz'
    rw [hv]; ring
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (this ▸ v.isUnit))

end ArithCoh
