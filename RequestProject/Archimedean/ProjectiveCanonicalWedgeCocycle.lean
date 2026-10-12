module

public import RequestProject.Archimedean.ProjectiveCoordinateTopWedge

/-! The signed actual projective top wedges obey the exact existing
PNTwist(-N-1) coefficient cocycle, on every common open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)
variable {k : Type*} [CommRing k]

 theorem projectiveSignedCoordinateTopWedge_coordinatePower
    (i j : Fin (N + 1)) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    projectiveSignedCoordinateTopWedge R N (k := k) j hj =
      (↑(coordinateRatioUnitOn R N i j hi hj ^ (-((N + 1 : ℕ) : ℤ))) :
        Γ(space R N, W)) •
      projectiveSignedCoordinateTopWedge R N (k := k) i hi := by
  classical
  by_cases hji : j = i
  · subst j
    rw [coordinateRatioUnitOn_self, one_zpow, Units.val_one, one_smul]
  · rw [projectiveSignedCoordinateTopWedge_transition R N (k := k) i j hji hi hj]
    congr 1

/-- The scalar is the literal restriction of the existing canonical-twist
cocycle, rather than a separately supplied transition function. -/
 theorem projectiveSignedCoordinateTopWedge_cocycle
    (i j : Fin (N + 1)) {W : (space R N).Opens}
    [Algebra k Γ(space R N, W)]
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    projectiveSignedCoordinateTopWedge R N (k := k) j hj =
      resO (le_inf hi hj)
        ((coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ))).transition i j) •
      projectiveSignedCoordinateTopWedge R N (k := k) i hi := by
  rw [projectiveSignedCoordinateTopWedge_coordinatePower R N (k := k) i j hi hj]
  congr 1

end ArithCoh.Projective
