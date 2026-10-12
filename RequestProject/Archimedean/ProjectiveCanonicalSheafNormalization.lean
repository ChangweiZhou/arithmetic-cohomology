import RequestProject.Archimedean.ProjectiveCanonicalSheafIso
import RequestProject.Archimedean.ChartCoordinateSheafificationSection
import RequestProject.Archimedean.ProjectiveCanonicalDifferentialSections

/-! The actual canonical-sheaf isomorphism has the original signed coordinate
wedge as its normalized local generator on every original chart subopen. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Archimedean ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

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
  trans projectiveSignedExteriorCoordinate R N i hi
    ((-1 : Γ(space R N, W)) ^ i.val • exteriorPower.ιMulti Γ(space R N, W) N v)
  · have hmap := chartCoordinateSheafificationIso_unit_apply (standardOpen R N)
      (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ)))
      ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
        (structureMap R N).kaehler.val)
      (fun j V hj => projectiveSignedExteriorCoordinate R N j hj)
      (by intro j V Z hj hZV x; exact projectiveSignedExteriorCoordinate_restrict R N j hj hZV x)
      (by intro j k V hj hk x; exact projectiveSignedExteriorCoordinate_cocycle R N j k hj hk x)
      (by intro x; apply Opens.mem_iSup.mp; rw [standardOpen_covers]; trivial)
      W ((-1 : Γ(space R N, W)) ^ i.val • exteriorPower.ιMulti Γ(space R N, W) N v)
    have hcoord := congrArg
      (chartSections (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ))) i hi) hmap
    rw [chartCoordinateComparison_chart] at hcoord
    exact hcoord
  rw [projectiveSignedExteriorCoordinate_apply]
  change (-1 : Γ(space R N, W)) ^ i.val *
    topExteriorBasisCoordinate (projectiveCoordinateSheafBasis R N i hi)
      ((-1 : Γ(space R N, W)) ^ i.val •
        exteriorPower.ιMulti Γ(space R N, W) N v) = 1
  rw [hv, map_smul, topExteriorBasisCoordinate_wedge]
  simp only [smul_eq_mul, mul_one]
  rw [← mul_pow]
  simp

end ArithCoh.Projective
