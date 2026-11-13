module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodAtlas
public import Mathlib.Topology.LocallyConstant.Basic

/-! The actual covering-chart transitions differ from the identity by genuine
periods. Discreteness forces this difference to be locally constant, without
assuming connected overlaps or supplying a translation compatibility law. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodTransitionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

def abelPeriodChartTransition (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p) :
    OpenPartialHomeomorph (AbelNormedPeriodSpace C σ hSmooth) (AbelNormedPeriodSpace C σ hSmooth) :=
  (abelPeriodChart C σ hSmooth p q).symm.trans (abelPeriodChart C σ hSmooth p r)

/-- The transition difference is in the exact original period image. -/
theorem abelPeriodChartTransition_sub_mem (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p) (z : AbelNormedPeriodSpace C σ hSmooth)
    (hz : z ∈ (abelPeriodChartTransition C σ hSmooth p q r).source) :
    abelPeriodChartTransition C σ hSmooth p q r z - z ∈
      abelNormedIntegralPeriods C σ hSmooth p := by
  apply (QuotientAddGroup.eq_iff_sub_mem
    (N := (abelNormedIntegralPeriods C σ hSmooth p).toAddSubgroup)
    (x := abelPeriodChartTransition C σ hSmooth p q r z) (y := z)).mp
  change abelPeriodProjection C σ hSmooth p
      (abelPeriodChart C σ hSmooth p r ((abelPeriodChart C σ hSmooth p q).symm z)) =
        abelPeriodProjection C σ hSmooth p z
  exact (abelPeriodProjection_chart C σ hSmooth p r
    ((abelPeriodChart C σ hSmooth p q).symm z) hz.2).trans
      (congrFun (abelPeriodChart_symm C σ hSmooth p q) z)

def abelPeriodChartDifference (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p)
    (z : (abelPeriodChartTransition C σ hSmooth p q r).source) :
    abelNormedIntegralPeriods C σ hSmooth p :=
  ⟨abelPeriodChartTransition C σ hSmooth p q r z.val - z.val,
    abelPeriodChartTransition_sub_mem C σ hSmooth p q r z.val z.property⟩

theorem abelPeriodChartDifference_continuous (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p) :
    Continuous (abelPeriodChartDifference C σ hSmooth p q r) :=
  ((abelPeriodChartTransition C σ hSmooth p q r).continuousOn_toFun.restrict.sub
    continuous_subtype_val).subtype_mk _

/-- Every overlap point has an actual neighborhood on which the transition
is translation by one element of the actual period module. -/
theorem abelPeriodChartTransition_locally_translation (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p) (z : AbelNormedPeriodSpace C σ hSmooth)
    (hz : z ∈ (abelPeriodChartTransition C σ hSmooth p q r).source) :
    ∃ ell : abelNormedIntegralPeriods C σ hSmooth p,
      ∃ W : Set (AbelNormedPeriodSpace C σ hSmooth), IsOpen W ∧ z ∈ W ∧
        W ⊆ (abelPeriodChartTransition C σ hSmooth p q r).source ∧
        ∀ w ∈ W, abelPeriodChartTransition C σ hSmooth p q r w = w + ell.val := by
  let T := abelPeriodChartTransition C σ hSmooth p q r
  let δ := abelPeriodChartDifference C σ hSmooth p q r
  have hδ : IsLocallyConstant δ :=
    (IsLocallyConstant.iff_continuous δ).mpr
      (abelPeriodChartDifference_continuous C σ hSmooth p q r)
  obtain ⟨U, hU, hzU, hconst⟩ := hδ.exists_open ⟨z, hz⟩
  refine ⟨δ ⟨z, hz⟩, Subtype.val '' U, T.open_source.isOpenMap_subtype_val U hU,
    ⟨⟨z, hz⟩, hzU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact w.property
  · rintro _ ⟨w, hw, rfl⟩
    have he := congrArg Subtype.val (hconst w hw)
    change T w.val - w.val = (δ ⟨z, hz⟩).val at he
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp he)

end ArithCoh.Archimedean.ThetaFamily
