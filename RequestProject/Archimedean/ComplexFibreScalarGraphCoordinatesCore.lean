module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence
public import RequestProject.Archimedean.ComplexFibreScalarFormL2Completion
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Exact original-object declaration slice; the broad comparison remains in its original facade. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarCoordinatesCorePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreScalarCoordinatesCorePointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreScalarCoordinatesCorePointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

abbrev ComplexFibreScalarGraphAmbient :=
  WithLp 2 (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ×
    ComplexFibreScalarFormL2 C σ hSmooth P)

/-- Literal smooth scalar pairs, using the existing scalar differential and
the actual a.e.-class map, before any comparison with the unit-line graph. -/
def complexFibreScalarGraphCoordinates :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ]
      ComplexFibreScalarGraphAmbient C σ hSmooth P A :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((complexFibreSmoothScalarToAreaL2 C σ hSmooth P A).prod
      ((complexFibreSmoothScalarFormToL2 C σ hSmooth P).comp
        (complexFibreGlobalScalarDbar C σ hSmooth)))

/-- The closed scalar graph is the closure of its independently specified
literal smooth pairs, not a graph defined by transport. -/
def complexFibreScalarClosedGraph :
    Submodule ℂ (ComplexFibreScalarGraphAmbient C σ hSmooth P A) :=
  (LinearMap.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)).topologicalClosure

theorem complexFibreScalarClosedGraph_isClosed :
    IsClosed (complexFibreScalarClosedGraph C σ hSmooth P A :
      Set (ComplexFibreScalarGraphAmbient C σ hSmooth P A)) :=
  (LinearMap.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)).isClosed_topologicalClosure

end ArithCoh.Archimedean
