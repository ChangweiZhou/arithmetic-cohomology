import RequestProject.Parshin.PrymFixedModelRealization.GeometricPiecesCore

/-!
# Actual H⁰ comparisons and residue overlap

The named foundational inputs are the weighted/ordinary Proj Koszul H⁰
comparisons, multiplication naturality, and residue-adjunction naturality.
Their targets are Γ of one actual coefficient line and its actual tensor
square, on one actual scheme open. The transition matrices and the finite
and infinity Petri determinant coordinates are conclusions, not fields.

This establishes a local direct-image section adapter. The construction of
the global stable weighted Proj, relative base-change/descent over the whole
parameter curve, and a global Cartier-pair isomorphism remain separate
geometric obligations. In particular this file does not claim that merely
supplying these local comparisons constructs that family or Cartier pair.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
open ArithCoh.Parshin.PrymDoubleConic

namespace ArithCoh.Parshin.PrymFixedModelRealization

variable {X : Scheme.{0}} (ω : X.Modules) (W : X.Opens)
  (s r : Γ(X, W)) (hsr : s * r = 1)

/-- Concrete naturality diagrams of the accepted Proj cohomology and
residue adjunction theorems. The polynomial overlap is the already proved
actual quotient-ring map `finiteToInfinity`, not a supplied frame matrix. -/
structure ResidueOverlapInput where
  finite : FiniteKoszulAdjunctionInput ω W s
  infinity : InfinityKoszulAdjunctionInput ω W r
  linear_residue_natural : ∀ x : WeightedLinearPiece s,
    infinityLinearCoordinateRingMap r (infinity.linear.symm (finite.linear x)) =
      (-r) • (finiteToInfinity s r hsr (weightedLinearCoordinateRingMap s x))
  quadratic_residue_natural : ∀ x : WeightedQuadraticPiece s,
    infinityQuadraticCoordinateRingMap r
      (infinity.quadratic.symm (finite.quadratic x)) =
        (r ^ 2) • (finiteToInfinity s r hsr
          (weightedQuadraticCoordinateRingMap s x))

namespace ResidueOverlapInput

variable {ω W s r hsr} (A : ResidueOverlapInput ω W s r hsr)

/-- Actual change of the two H⁰(ω) identifications, through their shared
actual Γ module. -/
def linearTransport :
    WeightedLinearPiece s →ₗ[Γ(X, W)] InfinityLinearPiece (R := Γ(X, W)) :=
  A.infinity.linear.symm.toLinearMap.comp A.finite.linear.toLinearMap

def quadraticTransport :
    WeightedQuadraticPiece s →ₗ[Γ(X, W)] InfinityQuadraticPiece r :=
  A.infinity.quadratic.symm.toLinearMap.comp A.finite.quadratic.toLinearMap

/-- Injectivity of the actual infinity-ring degree piece forces the
residue-normalized overlap. No transition matrix is assumed. -/
theorem linearTransport_eq :
    A.linearTransport = (-r) • linearPieceOverlapMap s := by
  apply LinearMap.ext
  intro x
  apply infinityLinearCoordinateRingMap_injective r
  change infinityLinearCoordinateRingMap r
    (A.infinity.linear.symm (A.finite.linear x)) = _
  rw [A.linear_residue_natural, LinearMap.smul_apply, map_smul]
  exact congrArg (fun y => (-r) • y)
    (LinearMap.congr_fun (linearPieceOverlapMap_ring s r hsr) x).symm

theorem quadraticTransport_eq :
    A.quadraticTransport = (r ^ 2) • quadraticPieceOverlapMap s r := by
  apply LinearMap.ext
  intro x
  apply infinityQuadraticCoordinateRingMap_injective r
  change infinityQuadraticCoordinateRingMap r
    (A.infinity.quadratic.symm (A.finite.quadratic x)) = _
  rw [A.quadratic_residue_natural, LinearMap.smul_apply, map_smul]
  exact congrArg (fun y => (r ^ 2) • y)
    (LinearMap.congr_fun (quadraticPieceOverlapMap_ring s r hsr) x).symm

/-- Transition matrix between bases of the same actual H⁰(ω). -/
theorem hodgeTransition_matrix :
    LinearMap.toMatrix A.finite.hodgeBasis A.infinity.hodgeBasis
      (LinearMap.id : Γ(ω, W) →ₗ[Γ(X, W)] Γ(ω, W)) =
        hodgeFrameTransition r := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (infinityLinearBasis (R := Γ(X, W))).repr
    (A.infinity.linear.symm (A.finite.linear (weightedLinearBasis s j))) i = _
  have h := LinearMap.congr_fun A.linearTransport_eq (weightedLinearBasis s j)
  change A.infinity.linear.symm (A.finite.linear (weightedLinearBasis s j)) = _ at h
  rw [h]
  simpa only [LinearMap.toMatrix_apply] using
    congrArg (fun M => M i j) (linearPieceOverlapMap_residue_matrix s r)

theorem bicanonicalTransition_matrix :
    LinearMap.toMatrix A.finite.bicanonicalBasis A.infinity.bicanonicalBasis
      (LinearMap.id : Γ(sheafTensor ω ω, W) →ₗ[Γ(X, W)]
        Γ(sheafTensor ω ω, W)) = quadraticFrameTransition r := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (infinityQuadraticBasis r).repr
    (A.infinity.quadratic.symm
      (A.finite.quadratic (weightedQuadraticBasis s j))) i = _
  have h := LinearMap.congr_fun A.quadraticTransport_eq (weightedQuadraticBasis s j)
  change A.infinity.quadratic.symm
    (A.finite.quadratic (weightedQuadraticBasis s j)) = _ at h
  rw [h]
  simpa only [LinearMap.toMatrix_apply] using
    congrArg (fun M => M i j) (quadraticPieceOverlapMap_residue_matrix s r)

/-- Derived Hodge determinant transition for actual sections. -/
theorem hodgeTransition_det :
    (LinearMap.toMatrix A.finite.hodgeBasis A.infinity.hodgeBasis
      (LinearMap.id : Γ(ω, W) →ₗ[Γ(X, W)] Γ(ω, W))).det = -r ^ 3 := by
  rw [A.hodgeTransition_matrix]
  exact hodgeFrameTransition_det r

/-- Derived bicanonical determinant transition for the actual square. -/
theorem bicanonicalTransition_det :
    (LinearMap.toMatrix A.finite.bicanonicalBasis A.infinity.bicanonicalBasis
      (LinearMap.id : Γ(sheafTensor ω ω, W) →ₗ[Γ(X, W)]
        Γ(sheafTensor ω ω, W))).det = r ^ 13 := by
  rw [A.bicanonicalTransition_matrix]
  exact quadraticFrameTransition_det r

/-- The two determinant coordinates come from actual section products. -/
theorem petri_determinant_coordinates :
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.finite.bicanonicalBasis
      A.finite.quadraticMonomialMap).det = s ∧
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.infinity.bicanonicalBasis
      A.infinity.quadraticMonomialMap).det = 1 :=
  ⟨A.finite.quadraticMonomialMap_det, A.infinity.quadraticMonomialMap_det⟩

/-- The actual determinant coordinates obey the common-section gluing
relation for the computed Petri transition `r`. This is the local part of
the intended global Cartier pair `(O(1),u)`, not a claimed global descent. -/
theorem petri_common_section_coordinate :
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.finite.bicanonicalBasis
      A.finite.quadraticMonomialMap).det * r =
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.infinity.bicanonicalBasis
      A.infinity.quadraticMonomialMap).det := by
  rw [A.finite.quadraticMonomialMap_det, A.infinity.quadraticMonomialMap_det]
  exact hsr

end ResidueOverlapInput

end ArithCoh.Parshin.PrymFixedModelRealization
