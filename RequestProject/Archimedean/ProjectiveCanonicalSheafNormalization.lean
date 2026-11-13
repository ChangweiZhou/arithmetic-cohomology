import RequestProject.Archimedean.ProjectiveCanonicalDifferentialSections
import RequestProject.Archimedean.ChartCoordinateSheafificationSection
import RequestProject.Archimedean.ProjectiveCanonicalSheafIso
import RequestProject.Archimedean.ChartCoordinateSheafificationNormalization

/-! Exact local normalization of the existing projective canonical-sheaf
isomorphism. The standard O(-N-1) coordinate generator maps back to (-1)^i
times the sheafification of the literal naturally ordered coordinate wedge. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Archimedean ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The sign-corrected coordinate has the sign-corrected ordered wedge as
the inverse image of one. The basis entries are the original restricted
coordinate differentials by `projectiveCoordinateSheafBasis_apply`. -/
theorem projectiveSignedExteriorCoordinate_symm_one (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    (projectiveSignedExteriorCoordinate R N i hi).symm 1 =
      (-1 : Γ(space R N, W)) ^ i.val •
        exteriorPower.ιMulti Γ(space R N, W) N
          (projectiveCoordinateSheafBasis R N i hi) := by
  apply (projectiveSignedExteriorCoordinate R N i hi).injective
  rw [LinearEquiv.apply_symm_apply, projectiveSignedExteriorCoordinate_apply]
  change 1 = (-1 : Γ(space R N, W)) ^ i.val *
    topExteriorBasisCoordinate (projectiveCoordinateSheafBasis R N i hi)
      ((-1 : Γ(space R N, W)) ^ i.val •
        exteriorPower.ιMulti Γ(space R N, W) N
          (projectiveCoordinateSheafBasis R N i hi))
  rw [map_smul, topExteriorBasisCoordinate_wedge]
  simp only [smul_eq_mul, mul_one]
  rw [← mul_pow]
  simp

/-- The actual canonical-to-twist map, on the image of the actual
sheafification unit, has precisely the existing signed projective coordinate. -/
theorem projectiveTopDifferentialsIsoTwist_chart_unit (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i)
    (x : ExteriorAlgebra.exteriorPower Γ(space R N, W) N
      Γ((structureMap R N).kaehler, W)) :
    twistChartSections R N (-((N + 1 : ℕ) : ℤ)) i hi
      ((projectiveTopDifferentialsIsoTwist R N).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (space R N).ringCatSheaf.val)).unit.app
          ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
            (structureMap R N).kaehler.val)).app (op W) x)) =
      projectiveSignedExteriorCoordinate R N i hi x := by
  exact chartCoordinateSheafificationIso_chart_unit (standardOpen R N)
    (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ)))
    ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
      (structureMap R N).kaehler.val)
    (fun j W hj => projectiveSignedExteriorCoordinate R N j hj)
    (fun j W V hj hVW y => projectiveSignedExteriorCoordinate_restrict R N j hj hVW y)
    (fun j k W hj hk y => projectiveSignedExteriorCoordinate_cocycle R N j k hj hk y)
    (fun x => by
      apply Opens.mem_iSup.mp
      rw [standardOpen_covers]
      trivial) i hi x

/-- The inverse of the existing canonical-to-twist isomorphism sends the
existing PNTwist standard chart generator to the signed ordered differential
wedge under the actual sheafification unit, on every chart subopen. -/
theorem projectiveTopDifferentialsIsoTwist_inv_chart_one (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    (projectiveTopDifferentialsIsoTwist R N).inv.val.app (op W)
      ((twistChartSections R N (-((N + 1 : ℕ) : ℤ)) i hi).symm 1) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (space R N).ringCatSheaf.val)).unit.app
        ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
          (structureMap R N).kaehler.val)).app (op W)
        ((-1 : Γ(space R N, W)) ^ i.val •
          exteriorPower.ιMulti Γ(space R N, W) N
            (projectiveCoordinateSheafBasis R N i hi)) := by
  calc
    _ = ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (space R N).ringCatSheaf.val)).unit.app
        ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
          (structureMap R N).kaehler.val)).app (op W)
        ((projectiveSignedExteriorCoordinate R N i hi).symm 1) := by
      exact chartCoordinateSheafificationIso_inv_chart (standardOpen R N)
        (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ)))
        ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
          (structureMap R N).kaehler.val)
        (fun j W hj => projectiveSignedExteriorCoordinate R N j hj)
        (fun j W V hj hVW y => projectiveSignedExteriorCoordinate_restrict R N j hj hVW y)
        (fun j k W hj hk y => projectiveSignedExteriorCoordinate_cocycle R N j k hj hk y)
        (fun x => by
          apply Opens.mem_iSup.mp
          rw [standardOpen_covers]
          trivial) i hi 1
    _ = _ := by rw [projectiveSignedExteriorCoordinate_symm_one]

/-- The same normalization with the literal restricted coordinate-differential
sections displayed, in increasing complementary-coordinate order. -/
theorem projectiveTopDifferentialsIsoTwist_inv_orderedDifferentials
    (i : Fin (N + 1)) {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    (projectiveTopDifferentialsIsoTwist R N).inv.val.app (op W)
      ((twistChartSections R N (-((N + 1 : ℕ) : ℤ)) i hi).symm 1) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (space R N).ringCatSheaf.val)).unit.app
        ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
          (structureMap R N).kaehler.val)).app (op W)
        ((-1 : Γ(space R N, W)) ^ i.val •
          exteriorPower.ιMulti Γ(space R N, W) N
            (fun a : Fin N => (structureMap R N).kaehler.presheaf.map
              (homOfLE hi).op (projectiveCoordinateDifferentialSection R N i a))) := by
  have hb :
      (projectiveCoordinateSheafBasis R N i hi :
        Fin N → Γ((structureMap R N).kaehler, W)) =
      fun a : Fin N => (structureMap R N).kaehler.presheaf.map
        (homOfLE hi).op (projectiveCoordinateDifferentialSection R N i a) :=
    funext (projectiveCoordinateSheafBasis_apply R N i hi)
  simpa only [hb] using projectiveTopDifferentialsIsoTwist_inv_chart_one R N i hi


theorem projectiveCanonicalSheafIso_coordinate_generator (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    chartSections (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ))) i hi
      ((projectiveTopDifferentialsIsoTwist R N).hom.val.app (op W)
        (((structureMap R N).topDifferentials N).presheaf.map (homOfLE hi).op
          (projectiveCanonicalDifferentialSection R N i))) = 1 := by
  rw [projectiveCanonicalDifferentialSection_restrict]
  let v := fun a => (structureMap R N).kaehler.presheaf.map (homOfLE hi).op
    (projectiveCoordinateDifferentialSection R N i a)
  have hv : v = projectiveCoordinateSheafBasis R N i hi := by
    funext a
    exact (projectiveCoordinateSheafBasis_apply R N i hi a).symm
  change chartSections _ i hi
    ((projectiveTopDifferentialsIsoTwist R N).hom.val.app (op W)
      ((-1 : Γ(space R N, W)) ^ i.val •
        moduleTopExteriorSectionMap (structureMap R N).kaehler N W
          (exteriorPower.ιMulti Γ(space R N, W) N v))) = 1
  rw [← map_smul]
  refine (projectiveTopDifferentialsIsoTwist_chart_unit R N i hi
    ((-1 : Γ(space R N, W)) ^ i.val •
      exteriorPower.ιMulti Γ(space R N, W) N v)).trans ?_
  rw [hv, ← projectiveSignedExteriorCoordinate_symm_one,
    LinearEquiv.apply_symm_apply]

end ArithCoh.Projective
