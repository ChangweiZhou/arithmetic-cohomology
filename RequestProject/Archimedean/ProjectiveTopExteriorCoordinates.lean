import RequestProject.Archimedean.ProjectiveCoordinateSheafBases
import RequestProject.Archimedean.TopExteriorBasisNaturality

/-! Exact top-exterior coordinates on every original projective chart subopen.
The bases are produced from the original coordinate differential sections. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveCoordinateSheafBasis (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    Module.Basis (Fin N) Γ(space R N, W) Γ((structureMap R N).kaehler, W) :=
  (projectiveCoordinateDifferentialSection_basis_on_all_subopens R N i W hi).choose

 theorem projectiveCoordinateSheafBasis_apply (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) (a : Fin N) :
    projectiveCoordinateSheafBasis R N i hi a =
      (structureMap R N).kaehler.presheaf.map (homOfLE hi).op
        (projectiveCoordinateDifferentialSection R N i a) :=
  (projectiveCoordinateDifferentialSection_basis_on_all_subopens R N i W hi).choose_spec a

 theorem projectiveCoordinateSheafBasis_restrict (i : Fin (N + 1))
    {W V : (space R N).Opens} (hi : W ≤ standardOpen R N i) (hVW : V ≤ W)
    (a : Fin N) :
    (structureMap R N).kaehler.presheaf.map (homOfLE hVW).op
      (projectiveCoordinateSheafBasis R N i hi a) =
        projectiveCoordinateSheafBasis R N i (hVW.trans hi) a := by
  rw [projectiveCoordinateSheafBasis_apply, projectiveCoordinateSheafBasis_apply]
  simp only [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
  rfl

 def projectiveTopExteriorCoordinate (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    ExteriorAlgebra.exteriorPower Γ(space R N, W) N Γ((structureMap R N).kaehler, W)
      ≃ₗ[Γ(space R N, W)] Γ(space R N, W) :=
  topExteriorBasisCoordinate (projectiveCoordinateSheafBasis R N i hi)

 theorem projectiveTopExteriorCoordinate_restrict (i : Fin (N + 1))
    {W V : (space R N).Opens} (hi : W ≤ standardOpen R N i) (hVW : V ≤ W)
    (x : ExteriorAlgebra.exteriorPower Γ(space R N, W) N
      Γ((structureMap R N).kaehler, W)) :
    projectiveTopExteriorCoordinate R N i (hVW.trans hi)
      ((PresheafOfModules.exteriorPower N (structureMap R N).kaehler.val).map
        (homOfLE hVW).op x) =
      resO hVW (projectiveTopExteriorCoordinate R N i hi x) :=
  topExteriorBasisCoordinate_naturality (space R N).presheaf
    (structureMap R N).kaehler.val N (homOfLE hVW).op
    (projectiveCoordinateSheafBasis R N i hi)
    (projectiveCoordinateSheafBasis R N i (hVW.trans hi))
    (projectiveCoordinateSheafBasis_restrict R N i hi hVW) x

end ArithCoh.Projective
