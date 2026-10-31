module

public import RequestProject.Archimedean.ComplexFibreScalarPositiveOperator

/-! The actual positive scalar operator kernel as a submodule of its genuine scalar L2 carrier. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set InnerProductSpace
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance complexFibreScalarKernelCarrierPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarKernelCarrierPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarKernelCarrierPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A

/-- The actual positive-operator kernel, defined by the original graph and zero output. -/
def complexFibreScalarPositiveKernel : Submodule ℂ E :=
  (L).graph.comap (LinearMap.inl ℂ E E)

theorem complexFibreScalarPositiveKernel_mem (f : E) :
    f ∈ complexFibreScalarPositiveKernel C σ hSmooth P A ↔ (f, 0) ∈ (L).graph := Iff.rfl

end ArithCoh.Archimedean
