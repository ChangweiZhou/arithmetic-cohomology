module

public import RequestProject.ProjectiveFiniteness.P0Twist
public import RequestProject.PNCohomology.TwistResolution
public import RequestProject.TwistGeneration.FiniteTwistSums
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.SheafCohomology.CoeffSheaf
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import RequestProject.ProjectiveFiniteness.TwistCohomologyFiniteCore

/-! Finite cohomology of the actual finite categorical sums of canonical twists. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Limits Opposite
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.TwistGeneration

local instance twistCohomologyHasFiniteBiproducts_TwistCohomology (X : Scheme.{0}) :
    HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts

namespace ArithCoh.ProjectiveFiniteness

end ArithCoh.ProjectiveFiniteness
