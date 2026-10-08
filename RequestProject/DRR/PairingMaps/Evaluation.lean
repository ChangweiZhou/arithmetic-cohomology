module

public import RequestProject.DRR.InsertionMaps.Tensor

/-!
# Actual cross-effect cancellation of insertion lines

For an actual insertion `i : A ⊗ C ≃ B`, evaluation constructs
`A ⊗ Bᵛ ≃ Cᵛ`. For a second insertion `j : D ⊗ F ≃ E`,
evaluation constructs `Dᵛ ⊗ E ≃ F`. Their tensor product is the
negative-divisor cross-effect map. No Picard equality or chosen generator
is used. These are ordinary line maps. Graded signs inside the supplied
insertions are retained. Compatibility of these ordinary tensor symmetries
with the complete graded determinant functor remains a separate obligation.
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

/-- Retained evaluation of the actual insertion map. -/
def insertionEvaluation [Module.Invertible R B] (i : A ⊗[R] C ≃ₗ[R] B) :
    (A ⊗[R] Module.Dual R B) ⊗[R] C ≃ₗ[R] R :=
  (TensorProduct.assoc R A (Module.Dual R B) C).trans
    ((TensorProduct.leftComm R A (Module.Dual R B) C).trans
      ((i.lTensor (Module.Dual R B)).trans (Module.Invertible.linearEquiv R B)))

@[simp] theorem insertionEvaluation_tmul [Module.Invertible R B]
    (i : A ⊗[R] C ≃ₗ[R] B) (a : A) (b : Module.Dual R B) (c : C) :
    insertionEvaluation i ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = b (i (a ⊗ₜ[R] c)) := by
  rfl

/-- The inverse quotient line is obtained by currying evaluation, not by
choosing an isomorphism from a Picard-class equality. -/
def quotientDual [Module.Invertible R B] (i : A ⊗[R] C ≃ₗ[R] B) :
    A ⊗[R] Module.Dual R B ≃ₗ[R] Module.Dual R C :=
  Module.Invertible.linearEquivDual (insertionEvaluation i)

@[simp] theorem quotientDual_tmul_apply [Module.Invertible R B]
    (i : A ⊗[R] C ≃ₗ[R] B) (a : A) (b : Module.Dual R B) (c : C) :
    quotientDual i (a ⊗ₜ[R] b) c = b (i (a ⊗ₜ[R] c)) := by
  rfl

/-- Actual cancellation of the left insertion factor. -/
def quotient [Module.Invertible R A] (i : A ⊗[R] C ≃ₗ[R] B) :
    Module.Dual R A ⊗[R] B ≃ₗ[R] C :=
  (i.symm.lTensor (Module.Dual R A)).trans
    (Module.Invertible.leftCancelEquiv C (Module.Invertible.linearEquiv R A))

@[simp] theorem quotient_tmul_insert [Module.Invertible R A]
    (i : A ⊗[R] C ≃ₗ[R] B) (a : A) (b : Module.Dual R A) (c : C) :
    quotient i (b ⊗ₜ[R] i (a ⊗ₜ[R] c)) = b a • c := by
  simp only [quotient, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The actual line representing the negative horizontal cross-effect. -/
abbrev CrossEffectLine (R : Type*) [CommRing R] (A B D E : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E] :=
  (A ⊗[R] Module.Dual R B) ⊗[R] (Module.Dual R D ⊗[R] E)

/-- Tensoring the two actual evaluation/cancellation maps gives the
inverse normalized quotient line `Cᵛ ⊗ F`. -/
def crossEffect [Module.Invertible R B] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E) :
    CrossEffectLine R A B D E ≃ₗ[R] Module.Dual R C ⊗[R] F :=
  TensorProduct.congr (quotientDual i) (quotient j)

@[simp] theorem crossEffect_tmul_insert [Module.Invertible R B] [Module.Invertible R D]
    (i : A ⊗[R] C ≃ₗ[R] B) (j : D ⊗[R] F ≃ₗ[R] E)
    (a : A) (b : Module.Dual R B) (d : D) (e : Module.Dual R D) (f : F) :
    crossEffect i j ((a ⊗ₜ[R] b) ⊗ₜ[R] (e ⊗ₜ[R] j (d ⊗ₜ[R] f))) =
      quotientDual i (a ⊗ₜ[R] b) ⊗ₜ[R] (e d • f) := by
  simp only [crossEffect, TensorProduct.congr_tmul, quotient_tmul_insert]

end ArithCoh.DRR.PairingMaps
