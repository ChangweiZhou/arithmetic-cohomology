module

public import RequestProject.Archimedean.ComplexFibrePrincipalChartKaehlerEvaluation
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-! Actual differential evaluation on a common principal chart overlap.
The other retained coordinate evaluates as the literal restricted transition
plus its retained center constant. Differentiation gives its transition
coefficient. The existing neighborhood equality then identifies that
coefficient with the derivative of the genuine full chart transition. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance kaehlerOverlapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance kaehlerOverlapSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) := affineSectionAlgebra (complexFibreMap C σ) W

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p q : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i0 : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen) (i1 : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (b : ComplexFibreChartSectionRing C σ hSmooth q)
  (hW0 : W = (complexFibre C σ).basicOpen a)
  (hW1 : W = (complexFibre C σ).basicOpen b)
  (r : ComplexFibreAffinePoint C σ W)

/-- The other original coordinate differential evaluates to the derivative
of the actual restricted transition, by its proved regular-coordinate formula. -/
theorem complexFibrePrincipalChartKaehlerEvaluation_otherCoordinate
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).target) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i0 a hW0 r z hz
      (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate)) = deriv ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)) z := by
  let centerValue := sectionEvaluation (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth q).center (complexFibreChosenChart C σ hSmooth q).coordinate
  have hcoord (w : ℂ) : (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i0 a hW0 r) w (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate) = ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)) w + centerValue := by
    have h := restrictChart_regularCoordinate (complexFibreMap C σ) i1 (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth q).isAffineOpen b i1 hW1)
      r (complexFibreChosenChart C σ hSmooth q).chart (complexFibreChosenChart C σ hSmooth q).coordinate centerValue (complexFibreChosenChart C σ hSmooth q).regularCoordinate ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm w)
    change (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r) ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm w) =
      sectionEvaluation (complexFibreMap C σ) ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm w) (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate) - centerValue at h
    rw [complexFibrePrincipalChartEvaluationAlgHom_apply]
    exact (sub_eq_iff_eq_add).mp h.symm
  rw [complexFibrePrincipalChartKaehlerEvaluation_D]
  calc
    deriv (fun w => (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i0 a hW0 r) w (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate)) z = deriv (fun w => ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)) w + centerValue) z :=
      congrArg (fun F : ℂ → ℂ => deriv F z) (funext hcoord)
    _ = deriv ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)) z := deriv_add_const centerValue

/-- The actual full transition coefficient is obtained from the original
restricted algebraic coordinate differential. Neighborhood agreement is
proved by the existing common-restriction theorem, never supplied here. -/
theorem complexFibrePrincipalChartKaehlerEvaluation_fullTransition
    (z : ℂ) (hz : z ∈ ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)).source) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i0 a hW0 r z hz.1
      (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) (affineSectionRestriction i1 (complexFibreChosenChart C σ hSmooth q).coordinate)) = deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans (complexFibreGlobalChartAt C σ hSmooth q)) z := by
  have heqOn := complexFibreGlobalChartAt_restrictTransition_eqOn
    C σ hSmooth p q i0 i1 (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth p).isAffineOpen a i0 hW0) (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) (complexFibreChosenChart C σ hSmooth q).isAffineOpen b i1 hW1) r
  have heq : (fun w => ((complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).symm.trans (complexFibrePrincipalChart C σ hSmooth q W i1 b hW1 r)) w) =ᶠ[𝓝 z] (fun w => ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans (complexFibreGlobalChartAt C σ hSmooth q)) w) := by
    filter_upwards [(complexFibrePrincipalChart C σ hSmooth p W i0 a hW0 r).open_target.mem_nhds hz.1] with w hw
    exact heqOn hw
  exact (complexFibrePrincipalChartKaehlerEvaluation_otherCoordinate
    C σ hSmooth p q W i0 i1 a b hW0 hW1 r z hz.1).trans heq.deriv_eq

end ArithCoh.Archimedean
