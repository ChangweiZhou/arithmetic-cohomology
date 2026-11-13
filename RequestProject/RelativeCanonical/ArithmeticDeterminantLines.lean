module
public import RequestProject.RelativeCanonical.ArithmeticConormalFrames
public import RequestProject.RelativeCanonical.DeterminantCocycle
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.PNSerreDuality.Canonical
public import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore

/-! Actual global determinant and normal-determinant lines of the arithmetic
surface's conormal frames, and the global adjunction candidate. Embedding
independence and the intrinsic omegaRel name are deliberately not asserted. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {K : Type} [Field K] [NumberField K]

end ArithCoh.RelativeCanonical
