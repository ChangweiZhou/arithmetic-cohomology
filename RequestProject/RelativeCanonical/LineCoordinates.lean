module
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Natural scalar coordinates derived from genuine local line-sheaf frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

/-! Genuine rank-one restriction coordinates are re-exported from `LocalLineFramesCore`. -/

/-! The original scalar transition identities are re-exported from `ModuleLineCoordinatesCore`. -/

end ArithCoh.RelativeCanonical
