module

public import RequestProject.Round4E.ProjectiveCurve
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual local Noetherianity of the canonical projective space. -/
@[expose] public section
set_option synthInstance.maxHeartbeats 2000
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The already constructed projective space is locally Noetherian over a Noetherian base. -/
theorem projectiveSpace_isLocallyNoetherian [IsNoetherianRing R] :
    IsLocallyNoetherian (space R N) := by
  haveI := structureMap_isProper R N
  exact LocallyOfFiniteType.isLocallyNoetherian (structureMap R N)

end ArithCoh.ClosedImmersion
