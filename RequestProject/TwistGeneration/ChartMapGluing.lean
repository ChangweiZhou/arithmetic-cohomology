module

public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.TwistGeneration.ChartMapCore
public import RequestProject.TwistGeneration.CanonicalTwistMapCore
public import RequestProject.TwistGeneration.ProjectiveTwistMapCore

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

end ArithCoh.Projective
