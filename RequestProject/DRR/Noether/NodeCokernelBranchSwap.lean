import RequestProject.DRR.Noether.NodeCokernelPresentationCoordinate
import RequestProject.Mumford.NodeBranchSwap

/-! Signed branch interchange on the actual nodal cotangent cokernel.
The map is descended from the original dualizing transport, using naturality
of the original Kähler-to-dualizing arrow. Its sign on base-ring constants is
proved before any determinant cancellation. -/

noncomputable section
set_option autoImplicit false
open ArithCoh.Mumford ArithCoh.Mumford.NodeBranchSwap

namespace ArithCoh.DRR.Noether

variable {R : Type*} [CommRing R] (π : R)
  (hπ : ∀ r : R, π * r = 0 → r = 0)

local instance nodeSwapPresentationSelfMulAction :
    MulAction (NodeRing R π) (NodeRing R π) := Monoid.toMulAction _
local instance nodeSwapPresentationSelfModule :
    Module (NodeRing R π) (NodeRing R π) := Semiring.toModule

/-- Descent of the literal signed dualizing map through the image of the
original canonical differential map. The latter's naturality proves descent. -/
def nodeCokernelBranchSwap :
    OriginalNodeCokernel π →ₗ[R] OriginalNodeCokernel π :=
  let S := LinearMap.range (nodeCanonicalMap R π)
  let f := (S.mkQ.restrictScalars R).comp (omegaSwap R π hπ)
  let hS : S.restrictScalars R ≤ LinearMap.ker f := by
    intro z hz
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    change S.mkQ (omegaSwap R π hπ (nodeCanonicalMap R π w)) = 0
    rw [nodeCanonicalMap_swap]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨kahlerSwap R π w, rfl⟩
  ((S.restrictScalars R).liftQ f hS).comp
    (Submodule.Quotient.restrictScalarsEquiv R S).symm.toLinearMap

/-- The quotient square retains the actual signed original dualizing map. -/
theorem nodeCokernelBranchSwap_mk (z : NodeOmega R π) :
    nodeCokernelBranchSwap π hπ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (omegaSwap R π hπ z) := rfl

/-- Branch exchange acts as minus one on the literal base-ring projection. -/
theorem nodeCokernelBranchSwap_baseProjection (r : R) :
    nodeCokernelBranchSwap π hπ (nodeCokernelBaseProjection π hπ r) =
      nodeCokernelBaseProjection π hπ (-r) := by
  change nodeCokernelBranchSwap π hπ (Submodule.Quotient.mk
      ((nodeOmegaEquiv hπ).symm (algebraMap R (NodeRing R π) r))) =
    Submodule.Quotient.mk
      ((nodeOmegaEquiv hπ).symm (algebraMap R (NodeRing R π) (-r)))
  rw [nodeCokernelBranchSwap_mk]
  congr 1
  apply (nodeOmegaEquiv hπ).injective
  rw [omegaSwap_frame_coordinate, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, (nodeSwap R π).commutes, map_neg]

/-- Surjectivity of the actual projection determines the sign on every class. -/
theorem nodeCokernelBranchSwap_apply (z : OriginalNodeCokernel π) :
    nodeCokernelBranchSwap π hπ z = -z := by
  obtain ⟨r, rfl⟩ := nodeCokernelBaseProjection_surjective π hπ z
  rw [nodeCokernelBranchSwap_baseProjection, map_neg]

/-- The descended original map is coherently involutive. -/
theorem nodeCokernelBranchSwap_twice (z : OriginalNodeCokernel π) :
    nodeCokernelBranchSwap π hπ (nodeCokernelBranchSwap π hπ z) = z := by
  rw [nodeCokernelBranchSwap_apply, nodeCokernelBranchSwap_apply, neg_neg]

/-- The actual relation inclusion commutes with the same minus-one lifts. -/
theorem nodeCokernelBranchSwap_relation (r : nodeCokernelRelationIdeal π hπ) :
    (nodeCokernelRelationIdeal π hπ).subtype
        ((LinearEquiv.neg R : nodeCokernelRelationIdeal π hπ ≃ₗ[R]
          nodeCokernelRelationIdeal π hπ) r) =
      (LinearEquiv.neg R : R ≃ₗ[R] R)
        ((nodeCokernelRelationIdeal π hπ).subtype r) := by
  exact map_neg _ r

end ArithCoh.DRR.Noether
