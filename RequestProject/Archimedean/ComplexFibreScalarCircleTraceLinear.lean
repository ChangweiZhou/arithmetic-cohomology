module

public import RequestProject.Archimedean.WentworthCircleTraceLinear
public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals
public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinearCore

set_option autoImplicit false

/-! The actual original scalar's constructed Cartesian trace is a real linear
map. The cutoff is fixed by the coordinate disk, independently of the field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarCircleTraceLinearTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

end ArithCoh.Archimedean
end
