import RequestProject.DRR.Noether.NodeCokernelBranchSwapDeterminant

/-! Transport the actual signed node presentation into its existing lattice
factors. The identifications are induced by the original algebraMap into the
number field. The determinant map is then built from the conjugated original
presentation lifts and identified with the signed tensor/dual map. -/

noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]
  (π : 𝓞 K) (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0)

/-- The original base-ring module in the determinant's unit lattice. -/
def nodeCokernelGeneratorLatticeEquiv :
    𝓞 K ≃ₗ[𝓞 K] (1 : (Submodule (𝓞 K) K)ˣ) :=
  (LinearEquiv.ofInjective (Algebra.linearMap (𝓞 K) K)
    RingOfIntegers.coe_injective).trans
    (LinearEquiv.ofEq _ _ Submodule.one_eq_range.symm)

/-- The actual geometric kernel in its original fractional-ideal image. -/
def nodeCokernelRelationLatticeEquiv :
    nodeCokernelRelationIdeal π hπ ≃ₗ[𝓞 K]
      quotientIdealUnit (nodeCokernelRelationIdeal π hπ)
        (nodeCokernelRelationIdeal_ne_bot π hπ) :=
  Submodule.equivMapOfInjective (Algebra.linearMap (𝓞 K) K)
    RingOfIntegers.coe_injective (nodeCokernelRelationIdeal π hπ)

theorem nodeCokernelGeneratorLatticeEquiv_coe (r : 𝓞 K) :
    (nodeCokernelGeneratorLatticeEquiv (K := K) r : K) =
      algebraMap (𝓞 K) K r := rfl

theorem nodeCokernelRelationLatticeEquiv_coe
    (r : nodeCokernelRelationIdeal π hπ) :
    (nodeCokernelRelationLatticeEquiv π hπ r : K) =
      algebraMap (𝓞 K) K (r : 𝓞 K) := rfl

/-- Conjugate the literal minus-one generator lift through its original embedding. -/
def nodeCokernelGeneratorLatticeSwap :
    (1 : (Submodule (𝓞 K) K)ˣ) ≃ₗ[𝓞 K] (1 : (Submodule (𝓞 K) K)ˣ) :=
  (nodeCokernelGeneratorLatticeEquiv (K := K)).symm.trans
    ((LinearEquiv.neg (𝓞 K) : 𝓞 K ≃ₗ[𝓞 K] 𝓞 K).trans
      (nodeCokernelGeneratorLatticeEquiv (K := K)))

/-- Conjugate the literal minus-one relation lift through the same kernel embedding. -/
def nodeCokernelRelationLatticeSwap :=
  (nodeCokernelRelationLatticeEquiv π hπ).symm.trans
    ((LinearEquiv.neg (𝓞 K) : nodeCokernelRelationIdeal π hπ ≃ₗ[𝓞 K]
      nodeCokernelRelationIdeal π hπ).trans (nodeCokernelRelationLatticeEquiv π hπ))

theorem nodeCokernelGeneratorLatticeSwap_eq_neg :
    nodeCokernelGeneratorLatticeSwap (K := K) = LinearEquiv.neg (𝓞 K) := by
  apply LinearEquiv.ext
  intro z
  change nodeCokernelGeneratorLatticeEquiv
      (-(nodeCokernelGeneratorLatticeEquiv (K := K)).symm z) = -z
  rw [map_neg, LinearEquiv.apply_symm_apply]

theorem nodeCokernelRelationLatticeSwap_eq_neg :
    nodeCokernelRelationLatticeSwap π hπ = LinearEquiv.neg (𝓞 K) := by
  apply LinearEquiv.ext
  intro z
  change nodeCokernelRelationLatticeEquiv π hπ
      (-(nodeCokernelRelationLatticeEquiv π hπ).symm z) = -z
  rw [map_neg, LinearEquiv.apply_symm_apply]

/-- The original quotient square after the canonical generator-lattice embedding. -/
theorem nodeCokernelLatticeSwap_projection
    (z : ↥((1 : (Submodule (𝓞 K) K)ˣ) : Submodule (𝓞 K) K)) :
    nodeCokernelBranchSwap π hπ (nodeCokernelBaseProjection π hπ
      ((nodeCokernelGeneratorLatticeEquiv (K := K)).symm z)) =
    nodeCokernelBaseProjection π hπ
      ((nodeCokernelGeneratorLatticeEquiv (K := K)).symm
        (nodeCokernelGeneratorLatticeSwap (K := K) z)) := by
  simp only [nodeCokernelBranchSwap_baseProjection,
    nodeCokernelGeneratorLatticeSwap_eq_neg, LinearEquiv.neg_apply, map_neg]

/-- The original relation inclusion square after both canonical embeddings. -/
theorem nodeCokernelLatticeSwap_relation
    (z : ↥((quotientIdealUnit (nodeCokernelRelationIdeal π hπ)
      (nodeCokernelRelationIdeal_ne_bot π hπ)) : Submodule (𝓞 K) K)) :
    nodeCokernelGeneratorLatticeEquiv
      ((nodeCokernelRelationIdeal π hπ).subtype
        ((nodeCokernelRelationLatticeEquiv π hπ).symm
          (nodeCokernelRelationLatticeSwap π hπ z))) =
    nodeCokernelGeneratorLatticeSwap (K := K)
      (nodeCokernelGeneratorLatticeEquiv
        ((nodeCokernelRelationIdeal π hπ).subtype
          ((nodeCokernelRelationLatticeEquiv π hπ).symm z))) := by
  rw [nodeCokernelRelationLatticeSwap_eq_neg,
    nodeCokernelGeneratorLatticeSwap_eq_neg]
  simp only [LinearEquiv.neg_apply, map_neg]

/-- Tensor/dual determinant transport of the actual conjugated presentation
lifts, whose original quotient and relation squares are proved above. -/
def nodeCokernelInducedBranchSwapDeterminant :
    nodeCokernelPresentationDetLine π hπ ≃ₗ[𝓞 K]
      nodeCokernelPresentationDetLine π hπ :=
  TensorProduct.congr (nodeCokernelGeneratorLatticeSwap (K := K))
    (nodeCokernelRelationLatticeSwap π hπ).symm.dualMap

/-- Identification of the original induced transport with the explicit signed
tensor/dual map, retaining both negative presentation lifts. -/
theorem nodeCokernelInducedBranchSwapDeterminant_eq :
    nodeCokernelInducedBranchSwapDeterminant π hπ =
      nodeCokernelBranchSwapDeterminant π hπ := by
  unfold nodeCokernelInducedBranchSwapDeterminant
  rw [nodeCokernelGeneratorLatticeSwap_eq_neg,
    nodeCokernelRelationLatticeSwap_eq_neg]
  rfl

/-- The original induced transport preserves the very same coordinate of
every integral determinant vector, hence the generic canonical section 1. -/
theorem nodeCokernelInducedBranchSwapDeterminant_coordinate
    (z : nodeCokernelPresentationDetLine π hπ) :
    nodeCokernelPresentationCoordinate π hπ
        (nodeCokernelInducedBranchSwapDeterminant π hπ z) =
      nodeCokernelPresentationCoordinate π hπ z := by
  rw [nodeCokernelInducedBranchSwapDeterminant_eq]
  exact nodeCokernelBranchSwapDeterminant_coordinate π hπ z

end ArithCoh.DRR.Noether
