module

public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Integral normalization of the actual cross-effect map

Rescaling the first insertion by an integral unit `u` and the second by `v`
rescales the constructed pairing by `u * v⁻¹`. A common unit normalization
therefore cancels. This proves a comparison law, not the existence of a
globally normalized Mumford section or that a generic scalar is integral.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

def scaleInsertion (i : A ⊗[R] C ≃ₗ[R] B) (u : Rˣ) : A ⊗[R] C ≃ₗ[R] B :=
  i.trans (LinearEquiv.smulOfUnit u)

theorem quotientDual_scale [Module.Invertible R B]
    (i : A ⊗[R] C ≃ₗ[R] B) (u : Rˣ) :
    quotientDual (scaleInsertion i u) =
      (quotientDual i).trans (LinearEquiv.smulOfUnit u) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  apply LinearMap.ext
  intro c
  change b ((u : R) • i (a ⊗ₜ[R] c)) = (u : R) • b (i (a ⊗ₜ[R] c))
  exact b.map_smul _ _

theorem quotient_scale_tmul_insert [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) (u : Rˣ) (a : A) (b : Module.Dual R A) (c : C) :
    quotient (scaleInsertion i u) (b ⊗ₜ[R] i (a ⊗ₜ[R] c)) =
      (u⁻¹ : Rˣ) • (b a • c) := by
  have h : scaleInsertion i u (((u⁻¹ : Rˣ) • a) ⊗ₜ[R] c) = i (a ⊗ₜ[R] c) := by
    change (u : R) • i ((((u⁻¹ : Rˣ) : R) • a) ⊗ₜ[R] c) = i (a ⊗ₜ[R] c)
    rw [← TensorProduct.smul_tmul', map_smul, smul_smul, Units.mul_inv, one_smul]
  rw [← h, quotient_tmul_insert]
  simp only [Units.smul_def, map_smul, smul_eq_mul, mul_smul]

theorem quotient_scale [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) (u : Rˣ) :
    quotient (scaleInsertion i u) =
      (quotient i).trans (LinearEquiv.smulOfUnit u⁻¹) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro b y
  obtain ⟨z, rfl⟩ := i.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul a c =>
    change quotient (scaleInsertion i u) (b ⊗ₜ[R] i (a ⊗ₜ[R] c)) =
      (u⁻¹ : Rˣ) • quotient i (b ⊗ₜ[R] i (a ⊗ₜ[R] c))
    rw [quotient_scale_tmul_insert, quotient_tmul_insert]

theorem tensor_unit_scalars (u v : Rˣ) :
    TensorProduct.congr (LinearEquiv.smulOfUnit u : A ≃ₗ[R] A)
      (LinearEquiv.smulOfUnit v : B ≃ₗ[R] B) =
        (LinearEquiv.smulOfUnit (u * v) : A ⊗[R] B ≃ₗ[R] A ⊗[R] B) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change ((u : R) • a) ⊗ₜ[R] ((v : R) • b) = ((u * v : Rˣ) : R) • (a ⊗ₜ[R] b)
  simpa only [Units.val_mul] using TensorProduct.smul_tmul_smul (u : R) (v : R) a b

/-- Relative normalization is retained as the actual unit `u * v⁻¹`. -/
theorem crossEffect_scale [Module.Invertible R B] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E) (u v : Rˣ) :
    crossEffect (scaleInsertion i u) (scaleInsertion j v) =
      (crossEffect i j).trans (LinearEquiv.smulOfUnit (u * v⁻¹)) := by
  unfold crossEffect
  rw [quotientDual_scale, quotient_scale, TensorProduct.congr_trans, tensor_unit_scalars]

/-- A common integral unit normalization cancels on the nose. -/
theorem crossEffect_common_normalization [Module.Invertible R B] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E) (u : Rˣ) :
    crossEffect (scaleInsertion i u) (scaleInsertion j u) = crossEffect i j := by
  rw [crossEffect_scale, mul_inv_cancel]
  apply LinearEquiv.ext
  intro z
  change (1 : R) • crossEffect i j z = crossEffect i j z
  exact one_smul R _

end ArithCoh.DRR.PairingMaps
