import GateASourceConstTower

/-! SOURCE ONLY. Restrict original closure automorphisms to the literal
coherent source fields BEFORE any native realization. No source/native
field identification, new roots, assumed action or eta datum is inserted. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateACanonicalActionOriginalField
open GateASourceConstants
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  (q : Kˣ) (r : ℕ → Ω) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = algebraMap K Ω (q : K))

private theorem prescribedRoot_ne_zero : r N ≠ 0 := by
  intro hz
  have he := hr
  rw [hz, zero_pow hN.ne'] at he
  exact ((map_ne_zero (algebraMap K Ω)).mpr q.ne_zero) he.symm

/-- Actual closure action preserves the source adjoin: its image of the
prescribed root differs by an Nth root of unity, and all such roots already
belong to the literal Kfield. -/
theorem sourceField_stable (σ : Ω ≃ₐ[K] Ω) {x : Ω} (hx : x ∈ Kfield K r N) :
    σ x ∈ Kfield K r N := by
  have hq : algebraMap K Ω (q : K) ≠ 0 :=
    (map_ne_zero (algebraMap K Ω)).mpr q.ne_zero
  have hroot : σ (r N) ∈ Kfield K r N := by
    have hz : (σ (r N) / r N) ^ N = 1 := by
      simp only [div_pow, ← map_pow, hr, σ.commutes, div_self hq]
    have hm := mul_mem (rootUnit_mem_Kfield (K := K) r hz) (root_mem_Kfield (K := K) r N)
    simpa only [div_mul_cancel₀ _ (prescribedRoot_ne_zero q r N hN hr)] using hm
  have hs : Kfield K r N ≤ (Kfield K r N).comap σ.toAlgHom := by
    rw [Kfield, IntermediateField.adjoin_le_iff]
    rintro y (rfl | hy)
    · exact hroot
    · change σ y ∈ Kfield K r N
      apply rootUnit_mem_Kfield r
      rw [← map_pow, hy, map_one]
  exact hs hx

/-- The ORIGINAL source-field action, constructed by restriction and its
actual inverse. It is not the native action on an unproved substitute field. -/
def sourceFieldAction (σ : Ω ≃ₐ[K] Ω) : Kfield K r N ≃ₐ[K] Kfield K r N where
  toFun x := ⟨σ x, sourceField_stable q r N hN hr σ x.property⟩
  invFun x := ⟨σ.symm x, sourceField_stable q r N hN hr σ.symm x.property⟩
  left_inv x := Subtype.ext (σ.left_inv x.val)
  right_inv x := Subtype.ext (σ.right_inv x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  commutes' a := Subtype.ext (σ.commutes a)

/-- Genuine group law comes from the original closure action. -/
theorem sourceFieldAction_mul (σ τ : Ω ≃ₐ[K] Ω) :
    sourceFieldAction q r N hN hr (σ*τ) =
      sourceFieldAction q r N hN hr σ * sourceFieldAction q r N hN hr τ := by
  ext x
  rfl
end Iut.SourceFaithful.GateACanonicalActionOriginalField
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalField.sourceField_stable
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalField.sourceFieldAction
#print axioms Iut.SourceFaithful.GateACanonicalActionOriginalField.sourceFieldAction_mul
