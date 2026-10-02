module
public import RequestProject.SheafCohomology.CoeffSheaf
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Tensor duality using finite projectivity rather than a basis of the coefficient module. -/
@[expose] public section
noncomputable section
open TensorProduct
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
variable (P H : Type) [AddCommGroup P] [Module R P] [AddCommGroup H] [Module R H]
variable [Module.Finite R P] [Module.Projective R P]
/-- Canonical tensor-dual comparison, from tensor-Hom and reflexivity. -/
def projectiveTensorDuality :
    Module.Dual R P ⊗[R] Module.Dual R H ≃ₗ[R] Module.Dual R (P ⊗[R] H) :=
  (TensorProduct.comm R _ _).trans
    ((ArithCoh.homDualTensorEquiv R (Module.Dual R P) (Module.Dual R H)).trans
      ((LinearEquiv.congrLeft (Module.Dual R H) R (Module.evalEquiv R P).symm).trans
        (TensorProduct.lift.equiv (RingHom.id R) P H R)))
/-- This is the actual evaluation pairing on pure tensors. -/
theorem projectiveTensorDuality_tmul (φ : Module.Dual R P) (ψ : Module.Dual R H)
    (p : P) (h : H) :
    projectiveTensorDuality R P H (φ ⊗ₜ[R] ψ) (p ⊗ₜ[R] h) = φ p * ψ h := by
  rfl
/-- The tensor comparison is contravariantly natural in the coefficient module. -/
theorem projectiveTensorDuality_natural
    {Q : Type} [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q] (f : P →ₗ[R] Q) :
    (projectiveTensorDuality R P H).toLinearMap.comp
        (f.dualMap.rTensor (Module.Dual R H)) =
      (f.rTensor H).dualMap.comp (projectiveTensorDuality R Q H).toLinearMap := by
  ext φ ψ p h
  rfl
variable {H' : Type} [AddCommGroup H'] [Module R H']
/-- Extend a specified perfect pairing by finite-projective coefficients. -/
def extendProjectivePairing (e : H' ≃ₗ[R] Module.Dual R H) :
    Module.Dual R P ⊗[R] H' ≃ₗ[R] Module.Dual R (P ⊗[R] H) :=
  (TensorProduct.congr (LinearEquiv.refl R (Module.Dual R P)) e).trans
    (projectiveTensorDuality R P H)
@[simp] theorem extendProjectivePairing_tmul (e : H' ≃ₗ[R] Module.Dual R H)
    (φ : Module.Dual R P) (t : H') (p : P) (h : H) :
    extendProjectivePairing R P H e (φ ⊗ₜ[R] t) (p ⊗ₜ[R] h) = φ p * e t h := rfl
/-- Evaluation against a pure coefficient is the actual tensor-Hom contraction. -/
theorem extendProjectivePairing_contract
    (e : H' ≃ₗ[R] Module.Dual R H) (t : Module.Dual R P ⊗[R] H') (p : P) (h : H) :
    extendProjectivePairing R P H e t (p ⊗ₜ[R] h) =
      e (ArithCoh.tensorToHomDual R (Module.Dual R P) H'
        ((TensorProduct.comm R (Module.Dual R P) H') t) (Module.Dual.eval R P p)) h := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ t =>
    change φ p * e t h = e (φ p • t) h
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
/-- The specified pairing's coefficient extension is natural for every coefficient map. -/
theorem extendProjectivePairing_natural
    {Q : Type} [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q]
    (e : H' ≃ₗ[R] Module.Dual R H) (f : P →ₗ[R] Q)
    (t : Module.Dual R Q ⊗[R] H') (z : P ⊗[R] H) :
    extendProjectivePairing R P H e (f.dualMap.rTensor H' t) z =
      extendProjectivePairing R Q H e t (f.rTensor H z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ t =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p h => rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
end ArithCoh.PNSerre
