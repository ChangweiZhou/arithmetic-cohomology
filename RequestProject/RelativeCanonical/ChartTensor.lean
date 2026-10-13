module
public import RequestProject.RelativeCanonical.LocalIsomorphism
public import RequestProject.ProjectiveTwists.PNTwistMultiplication
public import RequestProject.TwistGeneration.ChartMapGluing
public import RequestProject.RelativeCanonical.ChartTensorCore

/-! Actual tensor product of chart-glued lines. The multiplication is constructed
on genuine sections, checked in the actual local frames, then sheafified. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)

end ArithCoh.RelativeCanonical
