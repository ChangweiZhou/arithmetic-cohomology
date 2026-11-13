module

public import RequestProject.ProjectiveFiniteness.DimensionShift
public import RequestProject.ProjectiveFiniteness.QuasicoherentDimension
public import RequestProject.ProjectiveFiniteness.TwistCohomology
public import RequestProject.ProjectiveFiniteness.ProjectiveCohomologyCore

/-! All-degree projective finiteness from the constructed finite partial resolutions.
The resolution need not terminate: the terminal cohomology vanishes above N. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.ProjectiveFiniteness
variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : ℕ)
  (F : (space R N).Modules) [F.IsFinitePresentation]

end ArithCoh.ProjectiveFiniteness
