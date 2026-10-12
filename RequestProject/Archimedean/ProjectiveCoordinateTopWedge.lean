module

public import RequestProject.Archimedean.ProjectiveOrderedDifferentialMatrix
public import RequestProject.Archimedean.AlternatingMatrixAction

/-! Literal ordered and signed top wedges of the projective coordinate
universal differentials. The signed wedge has the exact negative
(dimension+1) coordinate-ratio transition required for the canonical twist. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)
variable {k : Type*} [CommRing k]

 def projectiveCoordinateTopWedge
    (i : Fin (N + 1)) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)] (hi : W ≤ standardOpen R N i) :
    ExteriorAlgebra.exteriorPower Γ(space R N, W) N (KaehlerDifferential k Γ(space R N, W)) :=
  exteriorPower.ιMulti Γ(space R N, W) N (fun a : Fin N =>
    KaehlerDifferential.D k Γ(space R N, W)
      (resO hi (coordinateSection R N i (i.succAbove a))))

 theorem projectiveCoordinateTopWedge_transition
    (i j : Fin (N + 1)) (hji : j ≠ i) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    projectiveCoordinateTopWedge R N (k := k) j hj =
      ((-1 : Γ(space R N, W)) ^ (i.val + j.val) *
        (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1)) •
      projectiveCoordinateTopWedge R N (k := k) i hi := by
  classical
  unfold projectiveCoordinateTopWedge
  simp_rw [projectiveOrderedDifferentialMatrix_action R N (k := k) i j hji hi hj]
  rw [ArithCoh.Archimedean.exteriorPower_matrix_action,
    projectiveOrderedDifferentialMatrix_det]

 def projectiveSignedCoordinateTopWedge
    (i : Fin (N + 1)) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)] (hi : W ≤ standardOpen R N i) :
    ExteriorAlgebra.exteriorPower Γ(space R N, W) N (KaehlerDifferential k Γ(space R N, W)) :=
  (-1 : Γ(space R N, W)) ^ i.val • projectiveCoordinateTopWedge R N (k := k) i hi

 theorem projectiveSignedCoordinateTopWedge_transition
    (i j : Fin (N + 1)) (hji : j ≠ i) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    projectiveSignedCoordinateTopWedge R N (k := k) j hj =
      (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1) •
      projectiveSignedCoordinateTopWedge R N (k := k) i hi := by
  rw [projectiveSignedCoordinateTopWedge, projectiveCoordinateTopWedge_transition R N (k := k) i j hji hi hj,
    smul_smul, projectiveSignedCoordinateTopWedge, smul_smul]
  congr 1
  rw [pow_add]
  have hs : (-1 : Γ(space R N, W)) ^ j.val * (-1) ^ j.val = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : Γ(space R N, W)) ^ j.val * (-1) ^ j.val) *
        ((-1) ^ i.val * (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) :
          Γ(space R N, W)) ^ (N + 1)) := by ring
    _ = _ := by rw [hs]; ring

end ArithCoh.Projective
