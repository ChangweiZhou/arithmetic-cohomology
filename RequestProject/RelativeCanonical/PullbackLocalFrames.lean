module
public import RequestProject.RelativeCanonical.ProjectiveCanonicalLineCore
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import RequestProject.RelativeCanonical.PullbackUnit
public import RequestProject.ProjectiveTwists.PNTwist
public import Mathlib.AlgebraicGeometry.Restrict

/-! Genuine local rank-one frames under pullback. All comparisons are actual
module-sheaf isomorphisms, built from functorial pullback and the structure unit. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}}

/-! Original canonical-line/frame declarations are re-exported from the narrow core. -/

end ArithCoh.RelativeCanonical
