module
public import RequestProject.Mumford.NodeIntrinsicConormalSwap

/-!
# The intrinsic branch-swap morphism of the actual nodal dualizing line

The preceding source constructs the genuine semilinear actions on the
original conormal submodule K and the alternating-form module Alt2(E).
This source forms the induced morphism on the ORIGINAL tensor product
K ⊗[A] Alt2(E), proves its pure-tensor action is precisely the tensor
of those two maps, then dualizes by evaluation to the ORIGINAL
NodeOmega = Hom_A(K ⊗ Alt2(E), A). The resulting dual map is proved to
be exactly NodeBranchSwap.omegaSwap, including its forced sign.

No global étale gluing or Mumford/Deligne metric result is asserted.
Lean source candidate; kernel checking still required.
-/
@[expose] public section
noncomputable section
open ArithCoh.Mumford
open scoped TensorProduct
namespace ArithCoh.Mumford.NodeIntrinsicAdjunctionDual
open NodeIntrinsicConormalSwap
variable (R : Type*) [CommRing R] (π : R)
abbrev A := NodeRing R π
abbrev K := nodeConormal R π
abbrev F := Alt2 (A R π) (NodeForms R π)
abbrev T := K R π ⊗[A R π] F R π
abbrev σ := NodeBranchSwap.nodeSwap R π

/-- On the conormal itself, the semilinear swap is the original
coordinate automorphism via the proved conormal frame. -/
theorem conormalSwap_frame
    (hπ : ∀ r : R, π * r = 0 → r = 0) (k : K R π) :
    (conormalEquiv hπ).symm (conormalSwap R π k) =
      σ R π ((conormalEquiv hπ).symm k) := by
  let a := (conormalEquiv hπ).symm k
  have hk : k = a • ⟨nodeDf R π, nodeDf_mem R π⟩ := by
    calc
      k = conormalEquiv hπ a := ((conormalEquiv hπ).apply_symm_apply k).symm
      _ = a • conormalEquiv hπ 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      _ = a • ⟨nodeDf R π, nodeDf_mem R π⟩ := by rw [conormalEquiv_one]
  rw [hk, conormalSwap_smul, conormalSwap_generator]
  rw [← conormalEquiv_one hπ, ← map_smul]
  simp only [LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]
  rw [← map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]

/-- The action on the alternating-form module is semilinear over σ. -/
theorem alternatingSwap_smul (a : A R π) (α : F R π) :
    alternatingSwap R π (a • α) = σ R π a • alternatingSwap R π α := by
  apply (alt2Frame (formsBasis R π)).injective
  rw [alternatingSwap_frame, map_smul, (alt2Frame (formsBasis R π)).map_smul,
    alternatingSwap_frame]
  change -(σ R π (a * alt2Frame (formsBasis R π) α)) =
    σ R π a * -(σ R π (alt2Frame (formsBasis R π) α))
  rw [map_mul]
  ring

/-- Formula of the ORIGINAL nodal tensor frame on pure tensors. -/
theorem tensorFrame_tmul
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (k : K R π) (α : F R π) :
    tensorFrame hπ (k ⊗ₜ[A R π] α) =
      (conormalEquiv hπ).symm k * alt2Frame (formsBasis R π) α := by
  simp only [tensorFrame, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- The unique semilinear tensor transport in the original canonical
adjunction frame, with its scalar determined by the two actual factors. -/
noncomputable def intrinsicTensorSwap
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z : T R π) : T R π :=
  (tensorFrame hπ).symm (-(σ R π (tensorFrame hπ z)))

theorem intrinsicTensorSwap_frame
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z : T R π) :
    tensorFrame hπ (intrinsicTensorSwap R π hπ z) =
      -(σ R π (tensorFrame hπ z)) := by
  simp only [intrinsicTensorSwap, LinearEquiv.apply_symm_apply]

theorem intrinsicTensorSwap_add
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z w : T R π) :
    intrinsicTensorSwap R π hπ (z + w) =
      intrinsicTensorSwap R π hπ z + intrinsicTensorSwap R π hπ w := by
  apply (tensorFrame hπ).injective
  simp only [intrinsicTensorSwap_frame, map_add, neg_add]

theorem intrinsicTensorSwap_smul
    (hπ : ∀ r : R, π * r = 0 → r = 0) (a : A R π) (z : T R π) :
    intrinsicTensorSwap R π hπ (a • z) =
      σ R π a • intrinsicTensorSwap R π hπ z := by
  apply (tensorFrame hπ).injective
  simp only [intrinsicTensorSwap_frame, map_smul]
  change -(σ R π (a * tensorFrame hπ z)) =
    σ R π a * -(σ R π (tensorFrame hπ z))
  rw [map_mul]
  ring

/-- This map is NOT an arbitrary tensor-line comparison: it is exactly
the tensor product of the ORIGINAL conormal and alternating-form
semilinear maps, on every pure tensor. -/
theorem intrinsicTensorSwap_tmul
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (k : K R π) (α : F R π) :
    intrinsicTensorSwap R π hπ (k ⊗ₜ[A R π] α) =
      (conormalSwap R π k) ⊗ₜ[A R π] (alternatingSwap R π α) := by
  apply (tensorFrame hπ).injective
  rw [intrinsicTensorSwap_frame, tensorFrame_tmul, tensorFrame_tmul,
      conormalSwap_frame R π hπ, alternatingSwap_frame, map_mul]
  ring

theorem intrinsicTensorSwap_twice
    (hπ : ∀ r : R, π * r = 0 → r = 0) (z : T R π) :
    intrinsicTensorSwap R π hπ (intrinsicTensorSwap R π hπ z) = z := by
  apply (tensorFrame hπ).injective
  rw [intrinsicTensorSwap_frame, intrinsicTensorSwap_frame]
  simp only [map_neg, NodeBranchSwap.nodeSwap_twice, neg_neg]

/-- The ORIGINAL canonical tensor generator has character -1. -/
theorem intrinsicTensorSwap_generator
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    intrinsicTensorSwap R π hπ ((tensorFrame hπ).symm 1) =
      -((tensorFrame hπ).symm 1) := by
  apply (tensorFrame hπ).injective
  rw [intrinsicTensorSwap_frame, map_neg (tensorFrame hπ),
    LinearEquiv.apply_symm_apply, map_one]

/-- True dual transport by precomposition with the induced intrinsic
tensor map, followed by the ring automorphism. No target-shaped
hypothesis or independent dualizing isomorphism is introduced. -/
def intrinsicOmegaSwap
    (hπ : ∀ r : R, π * r = 0 → r = 0) (φ : NodeOmega R π) :
    NodeOmega R π where
  toFun z := σ R π (φ (intrinsicTensorSwap R π hπ z))
  map_add' z w := by
    rw [intrinsicTensorSwap_add, map_add, map_add]
  map_smul' a z := by
    rw [intrinsicTensorSwap_smul, map_smul]
    change σ R π (σ R π a * φ (intrinsicTensorSwap R π hπ z)) =
      a * σ R π (φ (intrinsicTensorSwap R π hπ z))
    rw [map_mul, NodeBranchSwap.nodeSwap_twice]

/-- **Intrinsic tensor/dual endpoint:** the map induced by the ORIGINAL
conormal and alternating-form transports is exactly the earlier
signed dualizing comparison, as maps on EVERY element of NodeOmega. -/
theorem intrinsicOmegaSwap_eq_omegaSwap
    (hπ : ∀ r : R, π * r = 0 → r = 0) (φ : NodeOmega R π) :
    intrinsicOmegaSwap R π hπ φ = NodeBranchSwap.omegaSwap R π hπ φ := by
  apply (nodeOmegaEquiv hπ).injective
  rw [NodeBranchSwap.omegaSwap_frame_coordinate]
  rw [nodeOmegaEquiv_apply, nodeOmegaEquiv_apply]
  change σ R π (φ (intrinsicTensorSwap R π hπ
      (⟨nodeDf R π, nodeDf_mem R π⟩ ⊗ₜ (formsBasis R π).det))) =
    -(σ R π (φ
      (⟨nodeDf R π, nodeDf_mem R π⟩ ⊗ₜ (formsBasis R π).det)))
  simp only [← tensorFrame_symm_one hπ, intrinsicTensorSwap_generator]
  rw [map_neg φ, map_neg]

/-- The dual action on an arbitrary pure tensor is induced by the two
literal semilinear factors, not by an independently assigned scalar. -/
theorem intrinsicOmegaSwap_tmul
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (φ : NodeOmega R π) (k : K R π) (α : F R π) :
    intrinsicOmegaSwap R π hπ φ (k ⊗ₜ[A R π] α) =
      σ R π (φ ((conormalSwap R π k) ⊗ₜ[A R π]
        (alternatingSwap R π α))) := by
  change σ R π (φ (intrinsicTensorSwap R π hπ
    (k ⊗ₜ[A R π] α))) = _
  rw [intrinsicTensorSwap_tmul]

/-- Dual semilinearity follows from the actual tensor construction. -/
theorem intrinsicOmegaSwap_smul
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (a : A R π) (φ : NodeOmega R π) :
    intrinsicOmegaSwap R π hπ (a • φ) =
      σ R π a • intrinsicOmegaSwap R π hπ φ := by
  apply LinearMap.ext
  intro z
  change σ R π ((a • φ) (intrinsicTensorSwap R π hπ z)) =
    (σ R π a • intrinsicOmegaSwap R π hπ φ) z
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  change σ R π (a * φ (intrinsicTensorSwap R π hπ z)) =
    σ R π a * σ R π (φ (intrinsicTensorSwap R π hπ z))
  rw [map_mul]

/-- The induced true dual action is involutive independently of the
previous frame-level omegaSwap involution proof. -/
theorem intrinsicOmegaSwap_twice
    (hπ : ∀ r : R, π * r = 0 → r = 0) (φ : NodeOmega R π) :
    intrinsicOmegaSwap R π hπ (intrinsicOmegaSwap R π hπ φ) = φ := by
  apply LinearMap.ext
  intro z
  change σ R π (σ R π (φ (intrinsicTensorSwap R π hπ
    (intrinsicTensorSwap R π hπ z)))) = φ z
  rw [intrinsicTensorSwap_twice, NodeBranchSwap.nodeSwap_twice]

/-- Hence the intrinsic tensor-dual action really commutes with the
original node Kähler-to-dualizing map, with the required sign. -/
theorem intrinsicOmegaSwap_canonicalMap
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (η : Ω[NodeRing R π⁄R]) :
    intrinsicOmegaSwap R π hπ (nodeCanonicalMap R π η) =
      nodeCanonicalMap R π (NodeBranchSwap.kahlerSwap R π η) := by
  rw [intrinsicOmegaSwap_eq_omegaSwap]
  exact NodeBranchSwap.nodeCanonicalMap_swap R π hπ η

end ArithCoh.Mumford.NodeIntrinsicAdjunctionDual
