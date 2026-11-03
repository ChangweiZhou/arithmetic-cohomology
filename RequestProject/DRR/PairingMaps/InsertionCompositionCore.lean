module

public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Actual successive insertion and model-change cancellation

The original tensor insertion maps, their associativity, and cancellation of
the intermediate model comparison are exposed without arithmetic geometry
imports. This is the same algebra consumed by the original finite tower.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B C D E F G : Type*}
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
  [AddCommMonoid G] [Module R G]

/-- Insert first `C`, then `D`, retaining both actual insertion maps. -/
def composeInsertion (i : A ⊗[R] C ≃ₗ[R] B) (j : B ⊗[R] D ≃ₗ[R] E) :
    A ⊗[R] (C ⊗[R] D) ≃ₗ[R] E :=
  (TensorProduct.assoc R A C D).symm.trans ((i.rTensor D).trans j)

@[simp] theorem composeInsertion_tmul (i : A ⊗[R] C ≃ₗ[R] B)
    (j : B ⊗[R] D ≃ₗ[R] E) (a : A) (c : C) (d : D) :
    composeInsertion i j (a ⊗ₜ[R] (c ⊗ₜ[R] d)) = j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d) := by
  rfl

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

end ArithCoh.DRR.PairingMaps

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B B' C D E E' : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B']
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

/-- EXACT two-stage insertion MODEL-CHANGE cancellation:
one intermediate model is transported forward in the first
insertion and backwards in the second, so its comparison
vanishes in the full two-stage map on original tensor products.
The final normalized comparison remains. -/
theorem composeInsertion_modelsChange
    (i : A ⊗[R] C ≃ₗ[R] B)
    (j : B ⊗[R] D ≃ₗ[R] E)
    (i' : A ⊗[R] C ≃ₗ[R] B')
    (j' : B' ⊗[R] D ≃ₗ[R] E')
    (β : B ≃ₗ[R] B') (γ : E ≃ₗ[R] E')
    (hi : i.trans β = i')
    (hj : j.trans γ =
      (β.rTensor D).trans j') :
    (composeInsertion i j).trans γ = composeInsertion i' j' := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, TensorProduct.tmul_zero]
  | add c d hc hd =>
      simpa only [map_add, TensorProduct.tmul_add] using
        congrArg₂ (· + ·) hc hd
  | tmul c d =>
      have h1 := LinearEquiv.congr_fun hi (a ⊗ₜ[R] c)
      have h2 := LinearEquiv.congr_fun hj
        (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)
      change β (i (a ⊗ₜ[R] c)) = i' (a ⊗ₜ[R] c) at h1
      change γ (j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)) =
        j' (β (i (a ⊗ₜ[R] c)) ⊗ₜ[R] d) at h2
      change γ (j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)) =
        j' (i' (a ⊗ₜ[R] c) ⊗ₜ[R] d)
      rw [h2, h1]

end ArithCoh.DRR.PairingMaps
