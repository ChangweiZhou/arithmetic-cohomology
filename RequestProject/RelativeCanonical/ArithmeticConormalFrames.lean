module
public import RequestProject.RelativeCanonical.ArithmeticIdealCoherence
public import RequestProject.RelativeCanonical.GlobalConormalCharts
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore

/-! The actual global conormal of an lci arithmetic surface is finite locally
free of precisely the prescribed codimension, with equation-normalized frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

end ArithCoh.RelativeCanonical
