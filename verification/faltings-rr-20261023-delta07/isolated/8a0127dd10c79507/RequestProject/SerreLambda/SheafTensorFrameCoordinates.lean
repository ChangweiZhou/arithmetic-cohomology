module

public import RequestProject.SerreLambda.LineInverseNaturality
public import RequestProject.SerreLambda.SheafTensorSectionCore
public import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore

/-! Exact coordinates of the actual sheaf tensor product. The original
sheafification unit inserts pure section tensors; its naturality and triangle
identity identify these with the original chart multiplication. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

end ArithCoh.SerreLambda
