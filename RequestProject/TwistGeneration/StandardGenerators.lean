module
public import RequestProject.TwistGeneration.AffineFiniteSections
public import RequestProject.TwistGeneration.CoherentRestriction
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.ClosedImmersion.SectionModuleComparison
public import RequestProject.TwistGeneration.StandardGeneratorsCore

/-! Genuine finite generators on the canonical standard projective charts. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry
open ArithCoh.Projective ArithCoh.ClosedImmersion
namespace ArithCoh.TwistGeneration
variable (R : Type) [CommRing R] (N : ℕ)

end ArithCoh.TwistGeneration
