module

public import RequestProject.TwistGeneration.ProjectiveDenominators
public import RequestProject.TwistGeneration.ProjectiveTwistMapCore
public import RequestProject.TwistGeneration.ChartMapGluing
public import RequestProject.TwistGeneration.ProjectiveTwistExtensionCore

/-! TP2: constructive extension of an actual coordinate-chart section to an
actual morphism from a sufficiently negative canonical projective twist. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

end ArithCoh.TwistGeneration
