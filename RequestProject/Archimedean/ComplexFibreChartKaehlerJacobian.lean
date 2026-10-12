module

public import RequestProject.Archimedean.ComplexFibreChartKaehlerOverlap

/-! Every point of the genuine full chart overlap has an actual common
principal restriction whose constructed Kähler evaluator sends the original
first coordinate differential to one and the original second coordinate
differential to the full transition derivative. All refinement and analytic
properties are obtained from the existing original geometric construction.
This is a local differential/Jacobian identity, not an adjunction isomorphism. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance kaehlerJacobianPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance kaehlerJacobianSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) := affineSectionAlgebra (complexFibreMap C σ) W

/-- The local normalized Kähler evaluation of the genuine full transition,
with the actual common principal geometry constructed from the overlap point. -/
theorem complexFibreGlobalTransition_exists_kaehlerEvaluation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ) (hz : z ∈ ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans (complexFibreGlobalChartAt C σ hSmooth q)).source) :
    ∃ (W : (complexFibre C σ).Opens)
      (i0 : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen) (i1 : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
      (a : ComplexFibreChartSectionRing C σ hSmooth p)
      (b : ComplexFibreChartSectionRing C σ hSmooth q)
      (hW0 : W = (complexFibre C σ).basicOpen a)
      (hW1 : W = (complexFibre C σ).basicOpen b)
      (r : ComplexFibreAffinePoint C σ W)
      (hz0 : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).target),
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i0 a hW0 r z hz0
        (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) (affineSectionRestriction i0 (complexFibreChosenChart C σ hSmooth p).coordinate)) = 1 ∧
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i0 a hW0 r z hz0
        (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate)) = deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans (complexFibreGlobalChartAt C σ hSmooth q)) z := by
  obtain ⟨W, i0, i1, a, b, hW0, hW1, r, hdata⟩ :=
    complexFibreGlobalChartAt_transition_exists_commonPrincipal C σ hSmooth p q z hz
  obtain ⟨_, _, _, hzG, _, _, _, _, _⟩ := hdata
  have hz0 : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).target := hzG.1
  refine ⟨W, i0, i1, a, b, hW0, hW1, r, hz0, ?_, ?_⟩
  · exact complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i0 a hW0 r z hz0
  · exact complexFibrePrincipalChartKaehlerEvaluation_fullTransition
      C σ hSmooth p q W i0 i1 a b hW0 hW1 r z hzG

end ArithCoh.Archimedean
