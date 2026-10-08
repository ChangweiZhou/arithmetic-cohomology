module

public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Successive insertion and cancellation maps

The composite insertion is built from the two actual supplied maps and
tensor reassociation. Positive and inverse-quotient cancellation agree
with the corresponding successive constructions as actual linear
equivalences. No coherence equality is supplied as a hypothesis.
This concerns ordinary tensor/dual lines; geometric supported models and
their graded determinant-functor comparisons remain separate obligations.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B C D E F G : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- Insert first `C`, then `D`, retaining both actual insertion maps. -/
def composeInsertion (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    A ⊗[R] (C ⊗[R] D) ≃ₗ[R] E :=
  (TensorProduct.assoc R A C D).symm.trans ((i.rTensor D).trans j)

@[simp] theorem composeInsertion_tmul (i : A ⊗[R] C ≃ₗ[R] B)
    (j : B ⊗[R] D ≃ₗ[R] E) (a : A) (c : C) (d : D) :
    composeInsertion i j (a ⊗ₜ[R] (c ⊗ₜ[R] d)) = j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d) := by
  rfl

/-- Positive cancellation by undoing the second insertion and then
cancelling the first, retaining the actual intermediate target `B`. -/
def iteratedQuotient [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    Module.Dual R A ⊗[R] E ≃ₗ[R] C ⊗[R] D :=
  (j.symm.lTensor (Module.Dual R A)).trans
    ((TensorProduct.assoc R (Module.Dual R A) B D).symm.trans ((quotient i).rTensor D))

/-- Positive cancellation is coherent with successive actual insertions. -/
theorem quotient_compose [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    quotient (composeInsertion i j) = iteratedQuotient i j := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro f e
  obtain ⟨z, rfl⟩ := j.surjective e
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul b d =>
    obtain ⟨w, rfl⟩ := i.surjective b
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    | add x y hx hy =>
      simpa only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        using congrArg₂ (· + ·) hx hy
    | tmul a c =>
      have h := quotient_tmul_insert (composeInsertion i j) a f (c ⊗ₜ[R] d)
      simp only [composeInsertion_tmul] at h
      simp only [LinearEquiv.coe_toLinearMap]
      rw [h]
      simp only [iteratedQuotient, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        LinearEquiv.symm_apply_apply, TensorProduct.assoc_symm_tmul,
        LinearEquiv.rTensor_tmul, quotient_tmul_insert, TensorProduct.smul_tmul']

/-- Reorder the factors and evaluate the second insertion after applying
the first insertion. Its target is the actual inverse `D` quotient line. -/
def successiveDualCancellation [Module.Invertible R E]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    (A ⊗[R] Module.Dual R E) ⊗[R] C ≃ₗ[R] Module.Dual R D :=
  (TensorProduct.assoc R A (Module.Dual R E) C).trans
    ((TensorProduct.leftComm R A (Module.Dual R E) C).trans
      ((i.lTensor (Module.Dual R E)).trans
        ((TensorProduct.comm R (Module.Dual R E) B).trans (quotientDual j))))

/-- Retain the final evaluation of the inverse `D` line. -/
def iteratedDualEvaluation [Module.Invertible R E] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    (A ⊗[R] Module.Dual R E) ⊗[R] (C ⊗[R] D) ≃ₗ[R] R :=
  (TensorProduct.assoc R (A ⊗[R] Module.Dual R E) C D).symm.trans
    (((successiveDualCancellation i j).rTensor D).trans (Module.Invertible.linearEquiv R D))

/-- Inverse cancellation constructed from successive actual evaluations. -/
def iteratedQuotientDual [Module.Invertible R E] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    A ⊗[R] Module.Dual R E ≃ₗ[R] Module.Dual R (C ⊗[R] D) :=
  Module.Invertible.linearEquivDual (iteratedDualEvaluation i j)

@[simp] theorem iteratedQuotientDual_tmul_apply
    [Module.Invertible R E] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E)
    (a : A) (f : Module.Dual R E) (c : C) (d : D) :
    iteratedQuotientDual i j (a ⊗ₜ[R] f) (c ⊗ₜ[R] d) =
      quotientDual j (i (a ⊗ₜ[R] c) ⊗ₜ[R] f) d := by
  rfl

/-- Complete equality of inverse cancellation maps, not merely equality
of scalar values in a chosen integral frame. -/
theorem quotientDual_compose [Module.Invertible R E] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    quotientDual (composeInsertion i j) = iteratedQuotientDual i j := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a f
  apply TensorProduct.ext'
  intro c d
  simp only [LinearEquiv.coe_toLinearMap, quotientDual_tmul_apply,
    iteratedQuotientDual_tmul_apply, composeInsertion_tmul]

/-- The actual composite insertion is associative through the displayed
tensor reassociation. Signs already inside the insertions are retained. -/
theorem composeInsertion_assoc (i : A ⊗[R] C ≃ₗ[R] B)
    (j : B ⊗[R] D ≃ₗ[R] E) (k : E ⊗[R] F ≃ₗ[R] G) :
    composeInsertion (composeInsertion i j) k =
      (TensorProduct.congr (LinearEquiv.refl R A) (TensorProduct.assoc R C D F)).trans
        (composeInsertion i (composeInsertion j k)) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | add x y hx hy =>
    simpa only [map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
  | tmul x f =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add x y hx hy =>
      simpa only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        using congrArg₂ (· + ·) hx hy
    | tmul c d =>
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.assoc_tmul,
        composeInsertion_tmul]

variable {H I J : Type*}
  [AddCommGroup H] [Module R H] [AddCommGroup I] [Module R I]
  [AddCommGroup J] [Module R J]

/-- The full cross-effect comparison respects successive insertions on
both sides, with the negative and positive quotient directions explicit. -/
theorem crossEffect_compose
    [Module.Invertible R E] [Module.Invertible R D] [Module.Invertible R F]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E)
    (k : F ⊗[R] G ≃ₗ[R] H) (l : H ⊗[R] I ≃ₗ[R] J) :
    crossEffect (composeInsertion i j) (composeInsertion k l) =
      TensorProduct.congr (iteratedQuotientDual i j) (iteratedQuotient k l) := by
  unfold crossEffect
  rw [quotientDual_compose, quotient_compose]

end ArithCoh.DRR.PairingMaps
