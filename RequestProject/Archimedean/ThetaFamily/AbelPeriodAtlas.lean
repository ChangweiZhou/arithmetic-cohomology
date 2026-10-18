module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodQuotient
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Geometry.Manifold.ChartedSpace

/-! Actual inverse local charts of the period projection, using the proved
discrete subgroup. The quotient's previously constructed topology is retained.
Analytic transition compatibility is proved in the receiving owner. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodAtlasPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The actual quotient projection is a covering map because its actual kernel
is the proved discrete period subgroup. -/
theorem abelPeriodProjection_isCoveringMap (p : ComplexRationalPoint C σ) :
    IsCoveringMap (abelPeriodProjection C σ hSmooth p) := by
  letI : DiscreteTopology (abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (abelNormedIntegralPeriods C σ hSmooth p))
  exact ((abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap

/-- Choose an actual inverse projection chart at each quotient point. -/
def abelPeriodChartData (p : ComplexRationalPoint C σ)
    (q : AbelPeriodTorus C σ hSmooth p) :
    {c : OpenPartialHomeomorph (AbelPeriodTorus C σ hSmooth p) (AbelNormedPeriodSpace C σ hSmooth) //
      q ∈ c.source ∧ (c.symm : AbelNormedPeriodSpace C σ hSmooth → AbelPeriodTorus C σ hSmooth p) =
        abelPeriodProjection C σ hSmooth p} := by
  let x := Classical.choose (abelPeriodProjection_surjective C σ hSmooth p q)
  have hx := Classical.choose_spec (abelPeriodProjection_surjective C σ hSmooth p q)
  let h := (abelPeriodProjection_isCoveringMap C σ hSmooth p).isLocalHomeomorph x
  let e := Classical.choose h
  have he := (Classical.choose_spec h).1
  have heq := (Classical.choose_spec h).2
  refine ⟨e.symm, ?_, heq.symm⟩
  change q ∈ e.target
  rw [← hx]
  change abelPeriodProjection C σ hSmooth p x ∈ e.target
  rw [heq]
  exact e.map_source he

def abelPeriodChart (p : ComplexRationalPoint C σ)
    (q : AbelPeriodTorus C σ hSmooth p) :
    OpenPartialHomeomorph (AbelPeriodTorus C σ hSmooth p) (AbelNormedPeriodSpace C σ hSmooth) :=
  (abelPeriodChartData C σ hSmooth p q).val

theorem abelPeriodChart_mem_source (p : ComplexRationalPoint C σ)
    (q : AbelPeriodTorus C σ hSmooth p) : q ∈ (abelPeriodChart C σ hSmooth p q).source :=
  (abelPeriodChartData C σ hSmooth p q).property.1

theorem abelPeriodChart_symm (p : ComplexRationalPoint C σ)
    (q : AbelPeriodTorus C σ hSmooth p) :
    ((abelPeriodChart C σ hSmooth p q).symm :
      AbelNormedPeriodSpace C σ hSmooth → AbelPeriodTorus C σ hSmooth p) =
        abelPeriodProjection C σ hSmooth p :=
  (abelPeriodChartData C σ hSmooth p q).property.2

theorem abelPeriodProjection_chart (p : ComplexRationalPoint C σ)
    (q x : AbelPeriodTorus C σ hSmooth p)
    (hx : x ∈ (abelPeriodChart C σ hSmooth p q).source) :
    abelPeriodProjection C σ hSmooth p (abelPeriodChart C σ hSmooth p q x) = x := by
  rw [← abelPeriodChart_symm C σ hSmooth p q]
  exact (abelPeriodChart C σ hSmooth p q).left_inv hx

/-- The inverse covering charts form an actual atlas on the existing quotient. -/
instance abelPeriodTorus_chartedSpace (p : ComplexRationalPoint C σ) :
    ChartedSpace (AbelNormedPeriodSpace C σ hSmooth) (AbelPeriodTorus C σ hSmooth p) where
  atlas := Set.range (abelPeriodChart C σ hSmooth p)
  chartAt := abelPeriodChart C σ hSmooth p
  mem_chart_source := abelPeriodChart_mem_source C σ hSmooth p
  chart_mem_atlas q := ⟨q, rfl⟩

end ArithCoh.Archimedean.ThetaFamily
