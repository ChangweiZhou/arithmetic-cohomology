module

public import RequestProject.DRR.PairingMaps.Evaluation

/-! Naturality of the actual cross-effect map under integral line
isomorphisms. The negative factors use inverse dual maps. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B C A' B' C' D E F D' E' F' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F] [AddCommGroup D'] [Module R D']
  [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F']

def conjugateInsertion (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C')
    (i : A ⊗[R] C ≃ₗ[R] B) : A' ⊗[R] C' ≃ₗ[R] B' :=
  (TensorProduct.congr a.symm c.symm).trans (i.trans b)

@[simp] theorem conjugateInsertion_tmul (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (c : C ≃ₗ[R] C') (i : A ⊗[R] C ≃ₗ[R] B) (x : A) (z : C) :
    conjugateInsertion a b c i (a x ⊗ₜ[R] c z) = b (i (x ⊗ₜ[R] z)) := by
  simp only [conjugateInsertion, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply]

/-- The inverse quotient line transforms contravariantly. -/
theorem quotientDual_naturality [Module.Invertible R B] [Module.Invertible R B']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C')
    (i : A ⊗[R] C ≃ₗ[R] B) :
    (TensorProduct.congr a b.symm.dualMap).trans
        (quotientDual (conjugateInsertion a b c i)) =
      (quotientDual i).trans c.symm.dualMap := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x f
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := c.surjective z
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, quotientDual_tmul_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply, conjugateInsertion_tmul]

/-- The positive quotient line transforms covariantly. -/
theorem quotient_naturality [Module.Invertible R A] [Module.Invertible R A']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C')
    (i : A ⊗[R] C ≃ₗ[R] B) :
    (TensorProduct.congr a.symm.dualMap b).trans
        (quotient (conjugateInsertion a b c i)) =
      (quotient i).trans c := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro f y
  obtain ⟨z, rfl⟩ := i.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul x z =>
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul]
    rw [← conjugateInsertion_tmul a b c i x z, quotient_tmul_insert]
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply,
      quotient_tmul_insert, map_smul]

/-- The full actual cross-effect square commutes, with both inverse duals
explicit. No scalar from a class equality is supplied. -/
theorem crossEffect_naturality
    [Module.Invertible R B] [Module.Invertible R B']
    [Module.Invertible R D] [Module.Invertible R D']
    (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B') (c : C ≃ₗ[R] C')
    (d : D ≃ₗ[R] D') (e : E ≃ₗ[R] E') (f : F ≃ₗ[R] F')
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E) :
    (TensorProduct.congr (TensorProduct.congr a b.symm.dualMap)
      (TensorProduct.congr d.symm.dualMap e)).trans
        (crossEffect (conjugateInsertion a b c i) (conjugateInsertion d e f j)) =
      (crossEffect i j).trans (TensorProduct.congr c.symm.dualMap f) := by
  unfold crossEffect
  rw [← TensorProduct.congr_trans, quotientDual_naturality, quotient_naturality,
    TensorProduct.congr_trans]

end ArithCoh.DRR.PairingMaps
