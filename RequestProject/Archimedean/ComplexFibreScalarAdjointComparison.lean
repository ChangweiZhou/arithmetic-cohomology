module

public import RequestProject.Archimedean.ComplexFibreScalarClosedDbar
public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointGraph
public import RequestProject.Archimedean.LinearPMapUnitaryGraphComparison

/-!
# The actual scalar unbounded adjoint and its original unit-line comparison

The scalar adjoint is Mathlib's adjoint of the independently closed literal
scalar differential. Its domain and graph are identified with the original
integrated adjoint by the proved graph comparison and inner-product-preserving
unit maps. No pointwise formal-adjoint or canonical-measure formula is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarAdjointComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarAdjointComparisonPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarAdjointComparisonPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "T" => complexFibreScalarClosedDbar C σ hSmooth P A
local notation "Tunit" => complexFibreIntegratedDbarOperator C σ hSmooth O P A
  (complexFibreCanonicalUnitMetric C σ hSmooth)
local notation "U" => LinearIsometryEquiv.symm (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

/-- The actual Mathlib adjoint of the proved densely defined scalar operator. -/
def complexFibreScalarDbarAdjoint : F →ₗ.[ℂ] E := (T).adjoint

theorem complexFibreScalarDbarAdjoint_isClosed :
    (complexFibreScalarDbarAdjoint C σ hSmooth P A).IsClosed :=
  LinearPMap.adjoint_isClosed (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A)

/-- Exact adjoint graph comparison, deduced from the actual original dbar
graphs and the genuine scalar/unit Hilbert isometries. -/
theorem complexFibreScalarDbarAdjoint_graph_unit_iff (v : F) (u : E) :
    (v, u) ∈ (complexFibreScalarDbarAdjoint C σ hSmooth P A).graph ↔
      (V v, U u) ∈ (Tunit).adjoint.graph :=
  linearPMapAdjoint_graph_unitary_iff T Tunit U V
    (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A)
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth))
    (complexFibreScalarClosedDbar_graph_unit_iff C σ hSmooth P A) v u

/-- The actual adjoint domains correspond, not only a chosen smooth core. -/
theorem complexFibreScalarDbarAdjoint_domain_unit_iff (v : F) :
    v ∈ (complexFibreScalarDbarAdjoint C σ hSmooth P A).domain ↔
      V v ∈ (Tunit).adjoint.domain :=
  linearPMapAdjoint_domain_unitary_iff T Tunit U V
    (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A)
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth))
    (complexFibreScalarClosedDbar_graph_unit_iff C σ hSmooth P A) v

/-- The actual adjoint actions agree throughout their full corresponding domains. -/
theorem complexFibreScalarDbarAdjoint_apply_unit
    (v : (complexFibreScalarDbarAdjoint C σ hSmooth P A).domain) :
    U (complexFibreScalarDbarAdjoint C σ hSmooth P A v) =
      (Tunit).adjoint ⟨V v.val,
        (complexFibreScalarDbarAdjoint_domain_unit_iff C σ hSmooth P A v.val).mp v.property⟩ := by
  apply (Tunit).adjoint.mem_graph_snd_inj
    ((complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A v.val
      (complexFibreScalarDbarAdjoint C σ hSmooth P A v)).mp
      ((complexFibreScalarDbarAdjoint C σ hSmooth P A).mem_graph v))
    ((Tunit).adjoint.mem_graph _)
  rfl

abbrev ComplexFibreScalarAdjointGraphAmbient := WithLp 2 (F × E)

/-- The literal Hilbert graph of the actual scalar adjoint. -/
def complexFibreScalarAdjointGraph :
    Submodule ℂ (ComplexFibreScalarAdjointGraphAmbient C σ hSmooth P A) :=
  (complexFibreScalarDbarAdjoint C σ hSmooth P A).graph.comap
    (WithLp.linearEquiv 2 ℂ _).toLinearMap

def complexFibreScalarUnitAdjointGraphAmbientEquiv :
    ComplexFibreScalarAdjointGraphAmbient C σ hSmooth P A ≃ₗᵢ[ℂ]
      ComplexFibreIntegratedAdjointGraphAmbient C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  LinearIsometryEquiv.withLpProdCongr (p := 2) V U

theorem complexFibreScalarAdjointGraph_map_unit :
    (complexFibreScalarAdjointGraph C σ hSmooth P A).map
        (complexFibreScalarUnitAdjointGraphAmbientEquiv C σ hSmooth P A).toLinearMap =
      complexFibreIntegratedAdjointGraph C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A r.ofLp.1 r.ofLp.2).mp hr
  · intro hq
    obtain ⟨r, rfl⟩ := (complexFibreScalarUnitAdjointGraphAmbientEquiv C σ hSmooth P A).surjective q
    exact ⟨r, (complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A r.ofLp.1 r.ofLp.2).mpr hq, rfl⟩

end ArithCoh.Archimedean
