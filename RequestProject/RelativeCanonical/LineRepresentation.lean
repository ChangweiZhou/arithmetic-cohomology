module
public import RequestProject.RelativeCanonical.LineCocycle
public import RequestProject.RelativeCanonical.LocalIsomorphism
public import RequestProject.TwistGeneration.ChartMapGluing
public import RequestProject.RelativeCanonical.LineRepresentationCore

/-! An actual line sheaf is canonically represented by its own frame cocycle. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))

end ArithCoh.RelativeCanonical
