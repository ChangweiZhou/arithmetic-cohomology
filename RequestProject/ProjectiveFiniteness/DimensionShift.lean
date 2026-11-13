module

public import RequestProject.TwistGeneration.ResolutionLinearSequences
public import RequestProject.PNCohomology.LESFiniteness
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import RequestProject.ProjectiveFiniteness.DimensionShiftCore

/-! Finiteness descends one actual base-linear long exact sequence at a time. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.ProjectiveFiniteness

end ArithCoh.ProjectiveFiniteness
