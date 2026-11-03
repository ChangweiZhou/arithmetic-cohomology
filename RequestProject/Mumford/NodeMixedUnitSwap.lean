module
public import RequestProject.Mumford.NodeIntrinsicUnitAdjunction
public import RequestProject.Mumford.NodeIntrinsicAdjunctionDual

/-!
# Mixed unit rescaling / branch exchange on the original nodal complex

For a local unit u of any commutative base R, the original x-rescaling
F_x : A_{(ut)^e} → A_{t^e} and the original node branch involutions S
produce the y-rescaling F_y := S_old ∘ F_x ∘ S_new. This is the actual
coordinate change, not a line comparison hypothesis. We lift that same
conjugation to the PREVIOUSLY CONSTRUCTED intrinsic conormal⊗Alt2 tensor
maps and their true evaluation duals. The two minus signs cancel.

Original nodeCanonicalMap naturality then follows from the two existing
proved generatorwise naturality squares. General etale gluing and the
canonical global Mumford section remain separate obligations.

This is Lean source pending compilation, not a verified receipt.
-/
@[expose] public section
noncomputable section

open ArithCoh.Mumford
open scoped TensorProduct
namespace ArithCoh.Mumford.NodeMixedUnitSwap

variable {R : Type*} [CommRing R]

abbrev newπ (u : Rˣ) (t : R) (e : ℕ) : R := ((u : R) * t) ^ e
abbrev oldπ (t : R) (e : ℕ) : R := t ^ e
abbrev T (p : R) :=
  nodeConormal R p ⊗[NodeRing R p]
    Alt2 (NodeRing R p) (NodeForms R p)

/-- The original *y*-rescaling constructed by conjugating the original
*x*-rescaling between genuine nodal algebra equivalences. -/
def unitY (u : Rˣ) (t : R) (e : ℕ) :
    NodeRing R (newπ u t e) →ₐ[R] NodeRing R (oldπ t e) :=
  ((NodeBranchSwap.nodeSwap R (oldπ t e)).toAlgHom.comp
    (NodeChartUnit.unitChartNodeAlgHom u t e)).comp
      (NodeBranchSwap.nodeSwap R (newπ u t e)).toAlgHom

/-- Unlike the original F_x, this original ring hom fixes x. -/
theorem unitY_x (u : Rˣ) (t : R) (e : ℕ) :
    unitY u t e (nodeX R (newπ u t e)) = nodeX R (oldπ t e) := by
  simp [unitY, AlgHom.comp_apply,
    NodeBranchSwap.nodeSwap_x, NodeBranchSwap.nodeSwap_y,
    NodeChartUnit.unitChartNodeAlgHom_y]

/-- The conjugated map rescales y by exactly u^e. -/
theorem unitY_y (u : Rˣ) (t : R) (e : ℕ) :
    unitY u t e (nodeY R (newπ u t e)) =
      algebraMap R (NodeRing R (oldπ t e)) ((u : R) ^ e) *
        nodeY R (oldπ t e) := by
  simp [unitY, AlgHom.comp_apply, map_mul,
    NodeBranchSwap.nodeSwap_x, NodeBranchSwap.nodeSwap_y,
    NodeChartUnit.unitChartNodeAlgHom_x]

/-- The mixed coordinate-change square commutes on EVERY element of the
actual node ring, not merely on the two free polynomial generators. -/
theorem unitY_intertwines (u : Rˣ) (t : R) (e : ℕ)
    (z : NodeRing R (newπ u t e)) :
    NodeBranchSwap.nodeSwap R (oldπ t e)
      (NodeChartUnit.unitChartNodeAlgHom u t e z) =
      unitY u t e (NodeBranchSwap.nodeSwap R (newπ u t e) z) := by
  change NodeBranchSwap.nodeSwap R (oldπ t e)
    (NodeChartUnit.unitChartNodeAlgHom u t e z) =
    NodeBranchSwap.nodeSwap R (oldπ t e)
      (NodeChartUnit.unitChartNodeAlgHom u t e
        (NodeBranchSwap.nodeSwap R (newπ u t e)
          (NodeBranchSwap.nodeSwap R (newπ u t e) z)))
  rw [NodeBranchSwap.nodeSwap_twice]

/-- The original, intrinsic tensor y-change, assembled ONLY from the
previously constructed intrinsic tensor x-change and branch involutions. -/
def tensorUnitY (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (z : T (newπ u t e)) : T (oldπ t e) :=
  NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R (oldπ t e) hOld
    (NodeIntrinsicUnitAdjunction.tensorUnit u t e hNew hOld
      (NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R (newπ u t e) hNew z))

/-- Genuine mixed cocycle relation of the intrinsic tensor maps. -/
theorem tensorUnitY_intertwines (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (z : T (newπ u t e)) :
    NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R (oldπ t e) hOld
      (NodeIntrinsicUnitAdjunction.tensorUnit u t e hNew hOld z) =
    tensorUnitY u t e hNew hOld
      (NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R (newπ u t e) hNew z) := by
  unfold tensorUnitY
  rw [NodeIntrinsicAdjunctionDual.intrinsicTensorSwap_twice]

/-- In the original tensorFrame the two branch signs cancel,
so the intrinsic tensor y-map has exactly the original ring scalar F_y. -/
theorem tensorUnitY_frame (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (z : T (newπ u t e)) :
    tensorFrame hOld (tensorUnitY u t e hNew hOld z) =
      unitY u t e (tensorFrame hNew z) := by
  unfold tensorUnitY
  rw [NodeIntrinsicAdjunctionDual.intrinsicTensorSwap_frame,
    NodeIntrinsicUnitAdjunction.tensorUnit_frame,
    NodeIntrinsicAdjunctionDual.intrinsicTensorSwap_frame]
  simp only [map_neg, neg_neg, unitY, AlgHom.comp_apply]
  rfl

/-- The full original dualizing map under y-rescaling, obtained by
conjugating the existing unit-change dual with the intrinsic branch swap. -/
def omegaUnitY (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (φ : NodeOmega R (newπ u t e)) : NodeOmega R (oldπ t e) :=
  NodeBranchSwap.omegaSwap R (oldπ t e) hOld
    (NodeChartKaehlerPullback.omegaFramePullback u t e hNew hOld
      (NodeBranchSwap.omegaSwap R (newπ u t e) hNew φ))

/-- The original dualizing frame under y-rescaling has coefficient F_y.
Both branch-exchange signs cancel; no arbitrary normalization is used. -/
theorem omegaUnitY_frame (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (φ : NodeOmega R (newπ u t e)) :
    nodeOmegaEquiv hOld (omegaUnitY u t e hNew hOld φ) =
      unitY u t e (nodeOmegaEquiv hNew φ) := by
  unfold omegaUnitY
  rw [NodeBranchSwap.omegaSwap_frame_coordinate,
    NodeChartKaehlerPullback.omegaFramePullback_coord,
    NodeBranchSwap.omegaSwap_frame_coordinate]
  simp only [map_neg, neg_neg, unitY, AlgHom.comp_apply]
  rfl

/-- Original evaluation of the intrinsic branch-exchange tensor/dual pair.
This is a consequence of the previously proven original equality with
omegaSwap, not an axiom for the y-rescaling comparison. -/
theorem branchSwap_dual_evaluation (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (φ : NodeOmega R π) (z : T π) :
    (NodeBranchSwap.omegaSwap R π hπ φ)
      (NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R π hπ z) =
      NodeBranchSwap.nodeSwap R π (φ z) := by
  rw [← NodeIntrinsicAdjunctionDual.intrinsicOmegaSwap_eq_omegaSwap R π hπ φ]
  change NodeBranchSwap.nodeSwap R π
    (φ (NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R π hπ
      (NodeIntrinsicAdjunctionDual.intrinsicTensorSwap R π hπ z))) = _
  rw [NodeIntrinsicAdjunctionDual.intrinsicTensorSwap_twice]

/-- **Mixed intrinsic tensor/dual endpoint.** The actual y-rescaling
is dual to the genuine conormal/Alt2 tensor y-action on ALL tensors,
not merely on the chosen dualizing generator. -/
theorem omegaUnitY_tensorUnitY_evaluation (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (φ : NodeOmega R (newπ u t e)) (z : T (newπ u t e)) :
    (omegaUnitY u t e hNew hOld φ) (tensorUnitY u t e hNew hOld z) =
      unitY u t e (φ z) := by
  unfold omegaUnitY tensorUnitY
  rw [branchSwap_dual_evaluation (oldπ t e) hOld,
    NodeIntrinsicUnitAdjunction.omegaFramePullback_dual_evaluation,
    branchSwap_dual_evaluation (newπ u t e) hNew]
  rfl

/-- The genuine y-rescaling Kähler pullback, by the same coordinate
conjugation rather than a newly stipulated differential map. -/
def kaehlerUnitY (u : Rˣ) (t : R) (e : ℕ)
    (η : Ω[NodeRing R (newπ u t e)⁄R]) : Ω[NodeRing R (oldπ t e)⁄R] :=
  NodeBranchSwap.kahlerSwap R (oldπ t e)
    (NodeChartKaehlerPullback.kaehlerUnitPullback u t e
      (NodeBranchSwap.kahlerSwap R (newπ u t e) η))

/-- The original node Ω→ω canonical map is natural for the derived
y-rescaling, including the mixed branch-swap/unit diagram. -/
theorem nodeCanonicalMap_unitY_naturality (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, newπ u t e * r = 0 → r = 0)
    (hOld : ∀ r : R, oldπ t e * r = 0 → r = 0)
    (η : Ω[NodeRing R (newπ u t e)⁄R]) :
    omegaUnitY u t e hNew hOld
      (nodeCanonicalMap R (newπ u t e) η) =
      nodeCanonicalMap R (oldπ t e) (kaehlerUnitY u t e η) := by
  unfold omegaUnitY kaehlerUnitY
  rw [NodeBranchSwap.nodeCanonicalMap_swap R (newπ u t e) hNew,
    NodeChartKaehlerPullback.nodeCanonicalMap_unit_naturality u t e hNew hOld,
    NodeBranchSwap.nodeCanonicalMap_swap R (oldπ t e) hOld]

end ArithCoh.Mumford.NodeMixedUnitSwap
