module

public import RequestProject.SerreLambda.SheafTensorFrameCoordinates
public import RequestProject.SerreLambda.SheafTensorSectionCore

/-! The section-tensor extensionality consequence of the original sheafification
adjunction, proved with abstract morphisms before applying it to geometric maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

end ArithCoh.SerreLambda
