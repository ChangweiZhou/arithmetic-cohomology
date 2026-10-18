module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodChartTransitions
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Complex-analytic compatibility of the actual inverse projection charts.
Every transition is locally translation by a proved actual period, so the
existing manifold constructor applies without an assumed compatibility law. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves
open scoped Manifold

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodComplexManifoldPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

theorem abelPeriodChartTransition_contDiffOn (p : ComplexRationalPoint C σ)
    (q r : AbelPeriodTorus C σ hSmooth p) :
    ContDiffOn ℂ ω (abelPeriodChartTransition C σ hSmooth p q r)
      (abelPeriodChartTransition C σ hSmooth p q r).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨ell, W, hW, hzW, hWT, he⟩ :=
    abelPeriodChartTransition_locally_translation C σ hSmooth p q r z hz
  refine ⟨W, hW, hzW, ?_⟩
  exact (contDiff_id.add contDiff_const).contDiffOn.congr (fun w hw => he w hw.2)

/-- The existing compact period quotient has a complex-analytic atlas induced
by its actual covering projection. This is not yet a Picard classifier. -/
instance abelPeriodTorus_complexManifold (p : ComplexRationalPoint C σ) :
    IsManifold (𝓘(ℂ, AbelNormedPeriodSpace C σ hSmooth)) ω
      (AbelPeriodTorus C σ hSmooth p) := by
  apply isManifold_of_contDiffOn (𝓘(ℂ, AbelNormedPeriodSpace C σ hSmooth)) ω
    (AbelPeriodTorus C σ hSmooth p)
  rintro _ _ ⟨q, rfl⟩ ⟨r, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, Set.range_id, inter_univ] using
      abelPeriodChartTransition_contDiffOn C σ hSmooth p q r

end ArithCoh.Archimedean.ThetaFamily
