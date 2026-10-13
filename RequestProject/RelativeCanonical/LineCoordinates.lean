module
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.RelativeCanonical.LocalLineFramesCore

/-! Natural scalar coordinates derived from genuine local line-sheaf frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

end ArithCoh.RelativeCanonical
