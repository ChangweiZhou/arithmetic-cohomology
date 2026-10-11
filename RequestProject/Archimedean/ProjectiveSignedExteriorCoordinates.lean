import RequestProject.Archimedean.ProjectiveTopExteriorCoordinates
import RequestProject.Archimedean.ProjectiveCoordinateSheafDifferentials
import RequestProject.Archimedean.AlternatingMatrixAction

/-! Produced coordinates on the actual Kähler top-exterior presheaf obey
exactly the existing negative projective-twist cocycle. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveSignedExteriorCoordinate (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    ExteriorAlgebra.exteriorPower Γ(space R N, W) N Γ((structureMap R N).kaehler, W)
      ≃ₗ[Γ(space R N, W)] Γ(space R N, W) :=
  (projectiveTopExteriorCoordinate R N i hi).trans
    (LinearEquiv.smulOfUnit ((-1 : Γ(space R N, W)ˣ) ^ i.val))

 theorem projectiveSignedExteriorCoordinate_apply (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) (x) :
    projectiveSignedExteriorCoordinate R N i hi x =
      (-1 : Γ(space R N, W)) ^ i.val * projectiveTopExteriorCoordinate R N i hi x := by
  change (↑((-1 : Γ(space R N, W)ˣ) ^ i.val) : Γ(space R N, W)) •
    projectiveTopExteriorCoordinate R N i hi x = _
  simp

 theorem projectiveSignedExteriorCoordinate_restrict (i : Fin (N + 1))
    {W V : (space R N).Opens} (hi : W ≤ standardOpen R N i) (hVW : V ≤ W) (x) :
    projectiveSignedExteriorCoordinate R N i (hVW.trans hi)
      ((PresheafOfModules.exteriorPower N (structureMap R N).kaehler.val).map
        (homOfLE hVW).op x) =
      resO hVW (projectiveSignedExteriorCoordinate R N i hi x) := by
  rw [projectiveSignedExteriorCoordinate_apply, projectiveSignedExteriorCoordinate_apply,
    projectiveTopExteriorCoordinate_restrict, map_mul, map_pow, map_neg, map_one]

 theorem projectiveTopExteriorCoordinate_transition
    (i j : Fin (N + 1)) (hji : j ≠ i) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) (x) :
    projectiveTopExteriorCoordinate R N i hi x =
      (projectiveOrderedDifferentialMatrix R N i j hji hi hj).det *
        projectiveTopExteriorCoordinate R N j hj x := by
  let bi := projectiveCoordinateSheafBasis R N i hi
  let bj := projectiveCoordinateSheafBasis R N j hj
  let A := projectiveOrderedDifferentialMatrix R N i j hji hi hj
  have hC : (fun a => ∑ b, A a b • bi b) = bj := by
    funext a
    dsimp [bi, bj, A]
    simp_rw [projectiveCoordinateSheafBasis_apply]
    exact (projectiveCoordinateSheafDifferentialMatrix_action R N i j hji hi hj a).symm
  have hw := exteriorPower_matrix_action N A bi
  rw [hC] at hw
  have hx := (topExteriorBasisCoordinate bj).symm_apply_apply x
  change topExteriorBasisCoordinate bj x • exteriorPower.ιMulti Γ(space R N, W) N bj = x at hx
  change topExteriorBasisCoordinate bi x = A.det * topExteriorBasisCoordinate bj x
  calc
    _ = topExteriorBasisCoordinate bi
      (topExteriorBasisCoordinate bj x • exteriorPower.ιMulti Γ(space R N, W) N bj) :=
        congrArg (topExteriorBasisCoordinate bi) hx.symm
    _ = _ := by
      rw [hw, map_smul, map_smul, topExteriorBasisCoordinate_wedge]
      simp only [smul_eq_mul, mul_one]
      ring

 theorem projectiveSignedExteriorCoordinate_cocycle
    (i j : Fin (N + 1)) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) (x) :
    projectiveSignedExteriorCoordinate R N i hi x =
      resO (le_inf hi hj)
        ((coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ))).transition i j) *
      projectiveSignedExteriorCoordinate R N j hj x := by
  classical
  by_cases hji : j = i
  · subst j
    rw [(coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ))).identity i W hi]
    exact (one_mul _).symm
  · rw [projectiveSignedExteriorCoordinate_apply, projectiveSignedExteriorCoordinate_apply,
      projectiveTopExteriorCoordinate_transition R N i j hji hi hj,
      projectiveOrderedDifferentialMatrix_det]
    change (-1 : Γ(space R N, W)) ^ i.val *
      (((-1) ^ (i.val + j.val) *
        (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1)) * _) =
      (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1) * _
    rw [pow_add]
    have hn : (-1 : Γ(space R N, W)) ^ i.val * (-1) ^ i.val = 1 := by
      rw [← mul_pow]
      simp
    calc
      _ = ((-1 : Γ(space R N, W)) ^ i.val * (-1) ^ i.val) *
        ((↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1) *
          ((-1) ^ j.val * projectiveTopExteriorCoordinate R N j hj x)) := by ring
      _ = _ := by rw [hn, one_mul]

end ArithCoh.Projective
