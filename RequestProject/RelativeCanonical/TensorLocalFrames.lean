module
public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.RelativeCanonical.ChartTensor
public import RequestProject.RelativeCanonical.ProductChartCocycleCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore

/-! Genuine local freeness of the actual sheaf tensor product of two lines. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

end ArithCoh.RelativeCanonical
