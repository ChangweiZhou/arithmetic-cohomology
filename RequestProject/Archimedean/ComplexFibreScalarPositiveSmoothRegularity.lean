module

public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointSmoothRegularity
public import RequestProject.Archimedean.ComplexFibreScalarPositiveOperator

/-!
# Actual scalar positive-graph regularity for smooth output

The actual full scalar/unit graph comparison transports a positive-graph pair
with original smooth output to the original general line operator. Its proved
adjoint regularity makes the intermediate form smooth; the proved dbar
regularity then makes the input an original smooth section. The original
scalar/unit smooth-core equivalence recovers an original smooth scalar with
exactly the prescribed area-L2 class.

No input representative, PDE compatibility, kernel condition, or normalization
is assumed. The geometric area density remains the original arbitrary A.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

-- Use the already proved equivalence through its public laws.
attribute [local irreducible] complexFibreUnitLineScalarAreaL2Equiv

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarPositiveSmoothRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarPositiveSmoothRegularityPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarPositiveSmoothRegularityPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "e" => complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "J₀" => complexFibreLineL2Embedding C σ hSmooth O P A H
local notation "E₀" => complexFibreLineEnergySectionEquiv C σ hSmooth O P A H
local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A

/-- Every actual scalar positive-graph pair with an original smooth output
has an original globally smooth scalar representative of its input. -/
theorem complexFibreScalarPositiveDbar_graph_exists_smooth_input
    (u : E) (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hg : (u, complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) ∈ (Lscalar).graph) :
    ∃ t : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A t = u := by
  have hunit := (complexFibreScalarPositiveDbar_graph_unit_iff C σ hSmooth P A _ _).mp hg
  have hf : U (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) =
      J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) := by
    apply (e).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f).symm
  rw [hf] at hunit
  obtain ⟨s, hs⟩ := complexFibreIntegratedPositiveGraph_exists_smooth_input
    C σ hSmooth O P A H (U u) (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f) hunit
  refine ⟨(complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s, ?_⟩
  have hscalar := complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s)
  rw [LinearEquiv.apply_symm_apply] at hscalar
  calc
    _ = e (J₀ ((E₀).symm s)) := hscalar.symm
    _ = u := by rw [hs, LinearIsometryEquiv.apply_symm_apply]

/-- The same regularity statement on the genuine unbounded operator domain. -/
theorem complexFibreScalarPositiveDbar_exists_smooth_input
    (u : (Lscalar).domain) (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : Lscalar u = complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) :
    ∃ t : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A t = (u : E) := by
  have hg := (Lscalar).mem_graph u
  rw [hf] at hg
  exact complexFibreScalarPositiveDbar_graph_exists_smooth_input C σ hSmooth P A u.val f hg

end ArithCoh.Archimedean
