import RequestProject.Archimedean.ProjectiveCoordinateSheafDifferentials
import RequestProject.Archimedean.ModuleTopExteriorSection
import RequestProject.Archimedean.AlternatingMatrixAction

/-! Actual signed determinant-sheaf sections built from the original
projective Kähler coordinate sections, with their literal ratio transition. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveCanonicalDifferentialSection (i : Fin (N + 1)) :
    Γ((structureMap R N).topDifferentials N, standardOpen R N i) :=
  (-1 : Γ(space R N, standardOpen R N i)) ^ i.val •
    moduleTopExteriorSection (structureMap R N).kaehler N (standardOpen R N i)
      (projectiveCoordinateDifferentialSection R N i)

 theorem projectiveCanonicalDifferentialSection_restrict
    (i : Fin (N + 1)) {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    ((structureMap R N).topDifferentials N).presheaf.map (homOfLE hi).op
        (projectiveCanonicalDifferentialSection R N i) =
      (-1 : Γ(space R N, W)) ^ i.val •
        moduleTopExteriorSection (structureMap R N).kaehler N W
          (fun a => (structureMap R N).kaehler.presheaf.map (homOfLE hi).op
            (projectiveCoordinateDifferentialSection R N i a)) := by
  unfold projectiveCanonicalDifferentialSection
  rw [Scheme.Modules.map_smul]
  simp only [map_pow, map_neg, map_one]
  exact congrArg (fun s => (-1 : Γ(space R N, W)) ^ i.val • s)
    (moduleTopExteriorSection_restrict (structureMap R N).kaehler N hi
      (projectiveCoordinateDifferentialSection R N i))

 theorem projectiveCanonicalDifferentialSection_transition
    (i j : Fin (N + 1)) (hji : j ≠ i) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    ((structureMap R N).topDifferentials N).presheaf.map (homOfLE hj).op
        (projectiveCanonicalDifferentialSection R N j) =
      (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1) •
      ((structureMap R N).topDifferentials N).presheaf.map (homOfLE hi).op
        (projectiveCanonicalDifferentialSection R N i) := by
  classical
  let M := (structureMap R N).kaehler
  let v := fun a => M.presheaf.map (homOfLE hi).op
    (projectiveCoordinateDifferentialSection R N i a)
  let v' := fun a => M.presheaf.map (homOfLE hj).op
    (projectiveCoordinateDifferentialSection R N j a)
  have hcoords : v' = fun a => ∑ b,
      projectiveOrderedDifferentialMatrix R N i j hji hi hj a b • v b :=
    funext (projectiveCoordinateSheafDifferentialMatrix_action R N i j hji hi hj)
  have hw := exteriorPower_matrix_action N
    (projectiveOrderedDifferentialMatrix R N i j hji hi hj) v
  rw [← hcoords, projectiveOrderedDifferentialMatrix_det] at hw
  have hs : moduleTopExteriorSection M N W v' =
      ((-1 : Γ(space R N, W)) ^ (i.val + j.val) *
        (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) : Γ(space R N, W)) ^ (N + 1)) •
        moduleTopExteriorSection M N W v := by
    simpa only [map_smul] using congrArg (moduleTopExteriorSectionMap M N W) hw
  rw [projectiveCanonicalDifferentialSection_restrict,
    projectiveCanonicalDifferentialSection_restrict]
  change (-1 : Γ(space R N, W)) ^ j.val • moduleTopExteriorSection M N W v' =
    _ • ((-1 : Γ(space R N, W)) ^ i.val • moduleTopExteriorSection M N W v)
  rw [hs, smul_smul, smul_smul]
  congr 1
  rw [pow_add]
  have hn : (-1 : Γ(space R N, W)) ^ j.val * (-1) ^ j.val = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : Γ(space R N, W)) ^ j.val * (-1) ^ j.val) *
        ((-1) ^ i.val * (↑((coordinateRatioUnitOn R N i j hi hj)⁻¹) :
          Γ(space R N, W)) ^ (N + 1)) := by ring
    _ = _ := by rw [hn]; ring

end ArithCoh.Projective
