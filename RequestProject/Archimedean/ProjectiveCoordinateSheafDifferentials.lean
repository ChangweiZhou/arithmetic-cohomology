import RequestProject.Archimedean.ProjectiveCoordinateSheafBases
import RequestProject.Archimedean.ProjectiveOrderedDifferentialMatrix

/-! The natural-order ratio Jacobian acts on the genuine coordinate
sections of the actual projective Kähler module sheaf. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 theorem projectiveCoordinateDifferentialSection_restrict
    (i : Fin (N + 1)) (a : Fin N) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) :
    letI := (structureMap R N).sectionsAlgebra W
    (structureMap R N).kaehler.presheaf.map (homOfLE hi).op
        (projectiveCoordinateDifferentialSection R N i a) =
      (structureMap R N).kaehlerToSections W
        (KaehlerDifferential.D R Γ(space R N, W)
          (resO hi (coordinateSection R N i (i.succAbove a)))) := by
  let f := structureMap R N
  let U := standardOpen R N i
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra W
  letI : Algebra Γ(space R N, U) Γ(space R N, W) :=
    ((space R N).presheaf.map (homOfLE hi).op).hom.toAlgebra
  letI : IsScalarTower R Γ(space R N, U) Γ(space R N, W) :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      AnthropicKaehlerSmoothBasis.algebraMap_sections_eq f hi r)
  change f.kaehler.presheaf.map (homOfLE hi).op
    (f.kaehlerToSections U (KaehlerDifferential.D R Γ(space R N, U)
      (coordinateSection R N i (i.succAbove a)))) = _
  refine (AnthropicKaehlerSmoothBasis.res_toSh f hi
    (KaehlerDifferential.D R Γ(space R N, U)
      (coordinateSection R N i (i.succAbove a)))).trans ?_
  change f.kaehlerToSections W
    (KaehlerDifferential.map R R Γ(space R N, U) Γ(space R N, W)
      (KaehlerDifferential.D R Γ(space R N, U)
        (coordinateSection R N i (i.succAbove a)))) = _
  rw [KaehlerDifferential.map_D]
  rfl

 theorem projectiveCoordinateSheafDifferentialMatrix_action
    (i j : Fin (N + 1)) (hji : j ≠ i) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) (a : Fin N) :
    (structureMap R N).kaehler.presheaf.map (homOfLE hj).op
        (projectiveCoordinateDifferentialSection R N j a) =
      ∑ b, projectiveOrderedDifferentialMatrix R N i j hji hi hj a b •
        (structureMap R N).kaehler.presheaf.map (homOfLE hi).op
          (projectiveCoordinateDifferentialSection R N i b) := by
  let f := structureMap R N
  letI := f.sectionsAlgebra W
  simp_rw [projectiveCoordinateDifferentialSection_restrict]
  have h := congrArg (f.kaehlerToSectionsₗ W)
    (projectiveOrderedDifferentialMatrix_action R N (k := R) i j hji hi hj a)
  simpa only [map_sum, map_smul] using h

end ArithCoh.Projective
