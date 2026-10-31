import RequestProject.Deligne.Noether.ThetaCountF2

/-! # N07 (pointwise) in the consumer's shape

`faltingsModuliThetaCharacteristics_proof` is the statement of
`ArithCoh.Faltings.Noether.FaltingsModuliThetaCharacteristics g`
(rr/FaltingsIfaceModuli.lean on `claude/gifted-allen-66nogn`, commit 2bd4baeb4), with
`ArithCoh.Theta.HalfChar (Fin g)` and `HalfChar.dot` unfolded: `HalfChar ι` is the `abbrev`
`(ι → ZMod 2) × (ι → ZMod 2)` and `c.dot = Σ i, (c.1 i).val * (c.2 i).val`. So the consumer
closes its Prop by `fun hg => faltingsModuliThetaCharacteristics_proof g hg` (definitional
unfolding only). -/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

theorem f2Dot_eq_zero_iff_even {g : ℕ} (c : F2Char g) :
    f2Dot c.1 c.2 = 0 ↔ Even (∑ i, (c.1 i).val * (c.2 i).val) := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id, f2Dot]

/-- **N07, pointwise form** (consumer: `FaltingsModuliThetaCharacteristics g`). -/
theorem faltingsModuliThetaCharacteristics_proof (g : ℕ) :
    1 ≤ g →
      Fintype.card ((Fin g → ZMod 2) × (Fin g → ZMod 2)) = 2 ^ (2 * g) ∧
      (Finset.univ.filter fun c : (Fin g → ZMod 2) × (Fin g → ZMod 2) =>
          Even (∑ i, (c.1 i).val * (c.2 i).val)).card =
        2 ^ (g - 1) * (2 ^ g + 1) := by
  intro hg
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]; ring
  · have hf : (Finset.univ.filter fun c : (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) =>
          Even (∑ i, (c.1 i).val * (c.2 i).val)) =
        Finset.univ.filter fun c : F2Char (k + 1) => f2Dot c.1 c.2 = 0 :=
      Finset.filter_congr fun c _ => (f2Dot_eq_zero_iff_even c).symm
    rw [hf, show k + 1 - 1 = k by omega]
    exact nat_half_of_two_mul (two_mul_card_even_char (k + 1)) _ (by push_cast; ring)

end ArithCoh.Deligne.Noether
