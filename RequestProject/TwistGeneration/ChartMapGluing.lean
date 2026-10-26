module

public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.TwistGeneration.ChartMapCore
public import RequestProject.TwistGeneration.CanonicalTwistMapCore

/-!
# Maps from canonical twists, constructed by actual sheaf gluing

A dual-compatible family of sections gives a morphism from a chart-cocycle
module. Specializing to the canonical negative projective twist gives the map
whose chart frames are sent to the specified coefficient sections.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}}

end ArithCoh.Geom

namespace ArithCoh.Projective
open ArithCoh.Geom
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules)
  (m : ℕ) (t : ∀ j, Γ(F, standardOpen R N j))
  (ht : ∀ j k, moduleRes F inf_le_left (t j) =
    coordinateRatio R N j k ^ m • moduleRes F inf_le_right (t k))

include ht

/-- The constructed sheaf map sends the canonical chart frame to `t_j`. -/
@[simp] lemma twistMapOfCompatible_app_frame (j : Fin (N + 1)) :
    (twistMapOfCompatible R N F m t ht).app (standardOpen R N j)
      ((twistChartSections R N (-(m : ℤ)) j le_rfl).symm 1) = t j :=
  chartMap_app_frame (standardOpen R N) (coordinatePowerCocycle R N (-(m : ℤ))) F
    (standardOpen_covers R N) t (twistCoefficient_dual_compatible R N F m t ht) j

end ArithCoh.Projective
