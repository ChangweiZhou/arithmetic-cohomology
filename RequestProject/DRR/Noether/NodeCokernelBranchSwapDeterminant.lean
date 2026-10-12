import RequestProject.DRR.Noether.NodeCokernelBranchSwap

/-! The signed branch interchange on the actual node presentation determinant.
Both original presentation terms carry minus one. The negative-degree term
is transported contravariantly through its ordinary dual. Their signs cancel
on the literal tensor line, before coordinates or finite orders are taken. -/

noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain ArithCoh.SerreLambda
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.DRR.Noether

private theorem negTensorInverseDual_apply
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (z : M ⊗[R] Module.Dual R N) :
    TensorProduct.congr (LinearEquiv.neg R : M ≃ₗ[R] M)
      (LinearEquiv.neg R : N ≃ₗ[R] N).symm.dualMap z = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x φ =>
    rw [TensorProduct.congr_tmul]
    have hφ : (LinearEquiv.neg R : N ≃ₗ[R] N).symm.dualMap φ = -φ := by
      ext y
      change φ (-y) = -(φ y)
      exact map_neg φ y
    rw [hφ, LinearEquiv.neg_apply, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg]
  | add x y hx hy => rw [map_add, hx, hy]

variable {K : Type} [Field K] [NumberField K]
  (π : 𝓞 K) (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0)

/-- The determinant transport induced by the signed lifts of the actual
branch-swap presentation square: generator negation tensor inverse dual
relation negation. It is not defined to be the identity. -/
def nodeCokernelBranchSwapDeterminant :
    nodeCokernelPresentationDetLine π hπ ≃ₗ[𝓞 K]
      nodeCokernelPresentationDetLine π hπ :=
  TensorProduct.congr
    (LinearEquiv.neg (𝓞 K) : (1 : (Submodule (𝓞 K) K)ˣ) ≃ₗ[𝓞 K]
      (1 : (Submodule (𝓞 K) K)ˣ))
    (LinearEquiv.neg (𝓞 K) :
      quotientIdealUnit (nodeCokernelRelationIdeal π hπ)
        (nodeCokernelRelationIdeal_ne_bot π hπ) ≃ₗ[𝓞 K]
      quotientIdealUnit (nodeCokernelRelationIdeal π hπ)
        (nodeCokernelRelationIdeal_ne_bot π hπ)).symm.dualMap

/-- The two signed presentation lifts cancel algebraically on every original
integral determinant vector. No absolute value or norm is used. -/
theorem nodeCokernelBranchSwapDeterminant_apply
    (z : nodeCokernelPresentationDetLine π hπ) :
    nodeCokernelBranchSwapDeterminant π hπ z = z :=
  negTensorInverseDual_apply z

/-- Branch exchange preserves the literal original determinant coordinate. -/
theorem nodeCokernelBranchSwapDeterminant_coordinate
    (z : nodeCokernelPresentationDetLine π hπ) :
    nodeCokernelPresentationCoordinate π hπ
        (nodeCokernelBranchSwapDeterminant π hπ z) =
      nodeCokernelPresentationCoordinate π hπ z := by
  rw [nodeCokernelBranchSwapDeterminant_apply]

/-- Hence it preserves the canonical generic section's coefficient lattice,
with the same finite-place order, not only its Picard class. -/
theorem nodeCokernelBranchSwapDeterminant_sectionOrd
    (v : HeightOneSpectrum (𝓞 K)) :
    ArithCoh.Mumford.sectionOrd K v
      (LinearMap.range ((nodeCokernelPresentationCoordinate π hπ).comp
        (nodeCokernelBranchSwapDeterminant π hπ).toLinearMap)) (1 : K) =
      FractionalIdeal.count K v
        ((Ideal.span {π} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hmap : (nodeCokernelPresentationCoordinate π hπ).comp
      (nodeCokernelBranchSwapDeterminant π hπ).toLinearMap =
      nodeCokernelPresentationCoordinate π hπ := by
    apply LinearMap.ext
    intro z
    exact nodeCokernelBranchSwapDeterminant_coordinate π hπ z
  rw [hmap]
  exact nodeCokernelPresentationCoordinate_sectionOrd π hπ v

end ArithCoh.DRR.Noether
