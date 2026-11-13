module
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
public import RequestProject.RelativeCanonical.LineCoordinates
public import RequestProject.ProjectiveTwists.FiniteChartGluing
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Transition cocycle of an actual line sheaf with genuine local frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))

end ArithCoh.RelativeCanonical
