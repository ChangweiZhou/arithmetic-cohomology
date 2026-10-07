import RequestProject.Parshin.PrymMultiNode.GeometricK4Model
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ArithCoh.Parshin.PrymKernelTests

open ArithCoh.Parshin.PrymMultiNode

/- This file constructs normalization-coordinate multiplication models.
It does not construct a stable curve, its roots, or the geometric
identification of the coordinates with node leading coefficients. -/

/-- The three ordinary-edge pairings are (01,23), (02,13), (03,12).
Pulling the components into this order transports the existing four-cut
matching model without changing its multiplication. -/
def k4CutVertexPermutation (c : Fin 3) : Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, Equiv.swap 1 2,
    (Equiv.swap 2 3).trans (Equiv.swap 1 3)] c

def k4CutPullback (c : Fin 3) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun s i := s (k4CutVertexPermutation c i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def k4CutMatching (c : Fin 3) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  fourCycleMatching.comp (k4CutPullback c)

abbrev K4CutSections (c : Fin 3) := LinearMap.ker (k4CutMatching c)

theorem k4CutMatching_equations (s : Fin 4 → ℚ) :
    k4CutMatching 0 s = ![s 0-s 1,s 2-s 3] ∧
    k4CutMatching 1 s = ![s 0-s 2,s 1-s 3] ∧
    k4CutMatching 2 s = ![s 0-s 3,s 1-s 2] := by
  simp [k4CutMatching,k4CutPullback,k4CutVertexPermutation,fourCycleMatching,
    Equiv.swap_apply_def]

def k4CutSectionsTransport (c : Fin 3) : K4CutSections c ≃ₗ[ℚ] FourCycleSections where
  toFun s := ⟨k4CutPullback c s.val,s.property⟩
  invFun s := ⟨fun i => s.val ((k4CutVertexPermutation c).symm i),by
    change fourCycleMatching (fun i =>
      s.val ((k4CutVertexPermutation c).symm (k4CutVertexPermutation c i))) = 0
    simp only [Equiv.symm_apply_apply]
    exact s.property⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    simp [k4CutPullback]
  right_inv s := by
    apply Subtype.ext
    funext i
    simp [k4CutPullback]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def k4CutCoordinates (c : Fin 3) : (ℚ × ℚ) ≃ₗ[ℚ] K4CutSections c :=
  fourCycleCoordinates.trans (k4CutSectionsTransport c).symm

theorem k4CutCoordinates_apply (c : Fin 3) (x : ℚ × ℚ) (i : Fin 4) :
    (k4CutCoordinates c x).val i =
      (fourCycleCoordinates x).val ((k4CutVertexPermutation c).symm i) := rfl

theorem k4CutSections_rank (c : Fin 3) : Module.finrank ℚ (K4CutSections c) = 2 := by
  rw [(k4CutSectionsTransport c).finrank_eq]
  exact fourCycleSections_rank

/-- Products are taken in the actual component-coordinate ring ℚ⁴. -/
def k4CutComponentProduct (c : Fin 3) (s t : K4CutSections c) : Fin 4 → ℚ :=
  fun i => s.val i*t.val i

theorem k4CutComponentProduct_transport (c : Fin 3) (x y : ℚ × ℚ) (i : Fin 4) :
    k4CutComponentProduct c (k4CutCoordinates c x) (k4CutCoordinates c y) i =
      componentProduct (fourCycleCoordinates x) (fourCycleCoordinates y)
        ((k4CutVertexPermutation c).symm i) := rfl

theorem k4Cut_mixed_product_zero (c : Fin 3) :
    k4CutComponentProduct c (k4CutCoordinates c (1,0))
      (k4CutCoordinates c (0,1)) = 0 := by
  funext i
  rw [k4CutComponentProduct_transport,disjoint_section_component_product]
  rfl

def k4CutComponentMultiplication (c : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun z i := componentMultiplication z ((k4CutVertexPermutation c).symm i)
  map_add' z w := by
    funext i
    exact congrFun (map_add componentMultiplication z w) ((k4CutVertexPermutation c).symm i)
  map_smul' a z := by
    funext i
    exact congrFun (map_smul componentMultiplication a z) ((k4CutVertexPermutation c).symm i)

theorem k4CutComponentMultiplication_products (c : Fin 3) (x y : ℚ × ℚ) :
    k4CutComponentMultiplication c (sectionProduct x y) =
      k4CutComponentProduct c (k4CutCoordinates c x) (k4CutCoordinates c y) := by
  funext i
  rw [k4CutComponentProduct_transport]
  exact congrFun (componentMultiplication_sectionProduct x y)
    ((k4CutVertexPermutation c).symm i)

/-- Evaluate at one component of each ordinary node. Matching makes the
other endpoint coefficient equal. The stable-curve leading-coefficient
identification is an additional geometric realization problem. -/
def k4CutNodeProjection (c : Fin 3) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun s := ![s (k4CutVertexPermutation c 0),s (k4CutVertexPermutation c 2)]
  map_add' s t := by funext i; fin_cases i <;> rfl
  map_smul' a s := by funext i; fin_cases i <;> rfl

def k4SquareCoordinateInclusion : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun a := ![a 0,0,a 1]
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' a b := by funext i; fin_cases i <;> simp

def k4CutSquareComponents (c : Fin 3) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  (k4CutComponentMultiplication c).comp k4SquareCoordinateInclusion

theorem k4CutSquareComponents_basis (c : Fin 3) :
    k4CutSquareComponents c ![1,0] =
      k4CutComponentProduct c (k4CutCoordinates c (1,0)) (k4CutCoordinates c (1,0)) ∧
    k4CutSquareComponents c ![0,1] =
      k4CutComponentProduct c (k4CutCoordinates c (0,1)) (k4CutCoordinates c (0,1)) := by
  constructor
  · simpa [k4CutSquareComponents,k4SquareCoordinateInclusion,sectionProduct] using
      k4CutComponentMultiplication_products c (1,0) (1,0)
  · simpa [k4CutSquareComponents,k4SquareCoordinateInclusion,sectionProduct] using
      k4CutComponentMultiplication_products c (0,1) (0,1)

theorem k4CutSquares_node_coefficients (c : Fin 3) (a : Fin 2 → ℚ) :
    k4CutNodeProjection c (k4CutSquareComponents c a) = a := by
  funext i
  fin_cases i <;>
    simp [k4CutNodeProjection,k4CutSquareComponents,k4SquareCoordinateInclusion,
      k4CutComponentMultiplication,componentMultiplication]

/-- Ordinary-node edge indices in the fixed order 12,13,23,01,02,03. -/
def k4CutOrdinaryEdges (c : Fin 3) : Fin 2 → Fin 6 :=
  ![![3,2],![4,1],![5,0]] c

/-- Embed the two ordinary-node coefficients in the six-node coordinate
target, with zero coordinates at the four sign nodes. The assertion that
these are precisely geometric double-pole coefficients is not proved here. -/
def k4CutNodeEmbedding (c : Fin 3) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) where
  toFun a := ![![0,0,a 1,a 0,0,0],![0,a 1,0,0,a 0,0],![a 1,0,0,0,0,a 0]] c
  map_add' a b := by fin_cases c <;> funext i <;> fin_cases i <;> simp
  map_smul' a b := by fin_cases c <;> funext i <;> fin_cases i <;> simp

def k4CutLeadingProjection (c : Fin 3) : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
  (k4CutNodeEmbedding c).comp (k4CutNodeProjection c)

/-- The six source coordinates are the two selected squares from each cut. -/
def k4SelectedSquares (a : Fin 6 → ℚ) : Fin 3 → Fin 2 → ℚ :=
  ![![a 0,a 1],![a 2,a 3],![a 4,a 5]]

/-- Embedding the actual ordinary-node coefficients into all six edges.
Every edge occurs once among the three ordinary pairings. -/
def k4SquarePacket : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) where
  toFun a := ![a 5,a 3,a 1,a 0,a 2,a 4]
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' a b := by funext i; fin_cases i <;> rfl

theorem k4SquarePacket_assembled (a : Fin 6 → ℚ) :
    k4SquarePacket a = ∑ c : Fin 3,
      k4CutLeadingProjection c (k4CutSquareComponents c (k4SelectedSquares a c)) := by
  simp only [k4CutLeadingProjection,LinearMap.comp_apply,k4CutSquares_node_coefficients]
  funext i
  fin_cases i <;>
    simp [k4SquarePacket,k4CutNodeEmbedding,k4SelectedSquares,Fin.sum_univ_succ]

theorem k4SquarePacket_actual_coefficients (a : Fin 6 → ℚ) (c : Fin 3) (j : Fin 2) :
    k4SquarePacket a (k4CutOrdinaryEdges c j) =
      k4CutNodeProjection c (k4CutSquareComponents c (k4SelectedSquares a c)) j := by
  rw [k4CutSquares_node_coefficients]
  fin_cases c <;> fin_cases j <;> rfl

theorem k4SquarePacket_surjective : Function.Surjective k4SquarePacket := by
  intro b
  refine ⟨![b 3,b 2,b 4,b 1,b 5,b 0],?_⟩
  funext i; fin_cases i <;> rfl

theorem k4SquarePacket_injective : Function.Injective k4SquarePacket := by
  intro a b h
  funext i
  fin_cases i
  · exact congrFun h 3
  · exact congrFun h 2
  · exact congrFun h 4
  · exact congrFun h 1
  · exact congrFun h 5
  · exact congrFun h 0

/-- Row permutation corresponding to the assembled node coefficients. -/
def k4PacketRowPermutation : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 3) * (Equiv.swap 0 1) * (Equiv.swap 0 2) *
    (Equiv.swap 0 4) * (Equiv.swap 0 5)

def k4SquarePacketMatrix : Matrix (Fin 6) (Fin 6) ℚ :=
  k4PacketRowPermutation.permMatrix ℚ

theorem k4PacketRowPermutation_apply :
    (fun i => k4PacketRowPermutation i) = ![5,3,1,0,2,4] := by
  decide +kernel

theorem k4SquarePacketMatrix_mulVec (a : Fin 6 → ℚ) :
    k4SquarePacketMatrix.mulVec a = k4SquarePacket a := by
  rw [k4SquarePacketMatrix,Matrix.permMatrix_mulVec]
  funext i
  change a (k4PacketRowPermutation i) = k4SquarePacket a i
  rw [congrFun k4PacketRowPermutation_apply i]
  fin_cases i <;> rfl

theorem k4SquarePacketMatrix_determinant : k4SquarePacketMatrix.det = -1 := by
  rw [k4SquarePacketMatrix,Matrix.det_permutation]
  simp [k4PacketRowPermutation,Equiv.Perm.sign_mul]

end ArithCoh.Parshin.PrymKernelTests
