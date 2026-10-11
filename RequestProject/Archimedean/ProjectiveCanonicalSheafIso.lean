import RequestProject.Archimedean.ProjectiveSignedExteriorCoordinates
import RequestProject.Archimedean.ChartCoordinateSheafification
import RequestProject.ProjectiveTwists.PNTwist

/-! The actual sheafified top exterior power of the original projective
Kähler sheaf is the existing O(-N-1), using its exact coordinate cocycle. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveTopDifferentialsIsoTwist :
    (structureMap R N).topDifferentials N ≅ PNTwist R N (-((N + 1 : ℕ) : ℤ)) := by
  apply chartCoordinateSheafificationIso (standardOpen R N)
    (coordinatePowerCocycle R N (-((N + 1 : ℕ) : ℤ)))
    ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
      (structureMap R N).kaehler.val)
    (fun i W hi => projectiveSignedExteriorCoordinate R N i hi)
  · intro i W V hi hVW x
    exact projectiveSignedExteriorCoordinate_restrict R N i hi hVW x
  · intro i j W hi hj x
    exact projectiveSignedExteriorCoordinate_cocycle R N i j hi hj x
  · intro x
    apply Opens.mem_iSup.mp
    rw [standardOpen_covers]
    trivial

end ArithCoh.Projective
