module

public import RequestProject.Archimedean.ComplexFibreScalarClosedGraph
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarOperator

/-!
# The closed scalar Dolbeault operator of the literal smooth graph

The independently defined scalar graph has a single-valued derivative because
its image is the original integrated graph, whose input injectivity is proved
by localization. Its associated partial linear map is closed, densely defined
on the whole actual area-L2 space, and agrees with the original scalar dbar on
all smooth scalars. The graph comparison is a theorem about these independently
constructed operators, rather than a definition by conjugation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarClosedDbarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreScalarClosedDbarPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreScalarClosedDbarPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

def complexFibreScalarDbarProductGraph :
    Submodule ℂ (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) ×
      ComplexFibreScalarFormL2 C σ hSmooth P) :=
  (complexFibreScalarClosedGraph C σ hSmooth P A).comap
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

/-- Exact two-coordinate comparison of the independently closed graphs. -/
theorem complexFibreScalarDbarProductGraph_unit_iff
    (u : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A))
    (v : ComplexFibreScalarFormL2 C σ hSmooth P) :
    ((complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm u,
        complexFibreScalarUnitFormL2Equiv C σ hSmooth P v) ∈
      complexFibreIntegratedDbarProductGraph C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) ↔
      (u, v) ∈ complexFibreScalarDbarProductGraph C σ hSmooth P A :=
  complexFibreScalarUnitGraphAmbientEquiv_mem_iff C σ hSmooth P A
    (WithLp.toLp 2 (u, v))

/-- Single-valuedness comes from the already proved original graph
injectivity, transferred through the proved equality of closed graphs. -/
theorem complexFibreScalarDbarProductGraph_zero
    {v : ComplexFibreScalarFormL2 C σ hSmooth P}
    (hv : (0, v) ∈ complexFibreScalarDbarProductGraph C σ hSmooth P A) : v = 0 := by
  have hu := (complexFibreScalarDbarProductGraph_unit_iff C σ hSmooth P A 0 v).2 hv
  rw [map_zero] at hu
  have hz := complexFibreIntegratedDbarProductGraph_zero C σ hSmooth O P A
    (complexFibreCanonicalUnitMetric C σ hSmooth) hu
  apply (complexFibreScalarUnitFormL2Equiv C σ hSmooth P).injective
  simpa only [map_zero] using hz

/-- The scalar partial operator associated with the independently defined
closure of the literal scalar smooth graph. -/
def complexFibreScalarClosedDbar :
    Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A) →ₗ.[ℂ]
      ComplexFibreScalarFormL2 C σ hSmooth P :=
  (complexFibreScalarDbarProductGraph C σ hSmooth P A).toLinearPMap

theorem complexFibreScalarClosedDbar_graph :
    (complexFibreScalarClosedDbar C σ hSmooth P A).graph =
      complexFibreScalarDbarProductGraph C σ hSmooth P A := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u, v⟩ hp hu
  change u = 0 at hu
  subst u
  exact complexFibreScalarDbarProductGraph_zero C σ hSmooth P A hp

theorem complexFibreScalarClosedDbar_isClosed :
    (complexFibreScalarClosedDbar C σ hSmooth P A).IsClosed := by
  rw [LinearPMap.IsClosed, complexFibreScalarClosedDbar_graph]
  exact (complexFibreScalarClosedGraph_isClosed C σ hSmooth P A).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ
      (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A))
      (ComplexFibreScalarFormL2 C σ hSmooth P)).symm.continuous

theorem complexFibreScalarDbarProductGraph_smooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)) ∈
      complexFibreScalarDbarProductGraph C σ hSmooth P A :=
  (LinearMap.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)).le_topologicalClosure
    (LinearMap.mem_range_self _ f)

theorem complexFibreSmoothScalarToAreaL2_mem_dbarDomain
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f ∈
      (complexFibreScalarClosedDbar C σ hSmooth P A).domain := by
  have hg := complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  rw [← complexFibreScalarClosedDbar_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, _⟩ := hg
  change (g : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)) =
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f at hgf
  rw [← hgf]
  exact g.property

/-- The domain is dense in the entire actual scalar area-L2 space. -/
theorem complexFibreScalarClosedDbar_denseDomain :
    Dense ((complexFibreScalarClosedDbar C σ hSmooth P A).domain :
      Set (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A))) := by
  apply (complexFibreSmoothScalarToAreaL2_denseRange C σ hSmooth P A).mono
  rintro _ ⟨f, rfl⟩
  exact complexFibreSmoothScalarToAreaL2_mem_dbarDomain C σ hSmooth P A f

/-- The closed operator agrees with the existing global scalar dbar on
every genuine smooth scalar, in its independently defined form completion. -/
theorem complexFibreScalarClosedDbar_onSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarClosedDbar C σ hSmooth P A
      ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
        complexFibreSmoothScalarToAreaL2_mem_dbarDomain C σ hSmooth P A f⟩ =
      complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f) := by
  have hg := complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  rw [← complexFibreScalarClosedDbar_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, hgD⟩ := hg
  have he : g = ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarToAreaL2_mem_dbarDomain C σ hSmooth P A f⟩ := Subtype.ext hgf
  rw [← he]
  exact hgD

/-- The actual scalar closed operator and the existing original integrated
operator have exactly corresponding graphs under the genuine unit maps. -/
theorem complexFibreScalarClosedDbar_graph_unit_iff
    (u : Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A))
    (v : ComplexFibreScalarFormL2 C σ hSmooth P) :
    (u, v) ∈ (complexFibreScalarClosedDbar C σ hSmooth P A).graph ↔
      ((complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm u,
        complexFibreScalarUnitFormL2Equiv C σ hSmooth P v) ∈
        (complexFibreIntegratedDbarOperator C σ hSmooth O P A
          (complexFibreCanonicalUnitMetric C σ hSmooth)).graph := by
  rw [complexFibreScalarClosedDbar_graph, complexFibreIntegratedDbarOperator_graph]
  exact (complexFibreScalarDbarProductGraph_unit_iff C σ hSmooth P A u v).symm

end ArithCoh.Archimedean
