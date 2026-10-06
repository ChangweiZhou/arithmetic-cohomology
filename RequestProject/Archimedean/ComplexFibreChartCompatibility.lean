module

public import RequestProject.Archimedean.ComplexFibreRegularChart
public import RequestProject.Archimedean.AffineSchemePresentationTransitions

/-!
# Constructed complex-fibre charts with proved local compatibility

Two independently prescribed genuine fibre points receive independently
constructed affine regular charts. At every genuine common point of their
sources, the charts admit a common principal refinement with actual analytic
complex transition and inverse. All analytic chart properties are proved from
the constructions; only generic-fibre smooth relative dimension one is assumed.

The conclusion is local on the common principal refinement. It does not claim
a global complex-point topology, a transition on the entire global overlap,
atlas gluing, analytic compactness, or a Dolbeault/current complex.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Independently constructed actual fibre charts are locally compatible at every genuine
common source point, by derived regular coordinates and actual localization. -/
theorem complexFibre_exists_pair_affineRegularCharts_compatible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (r₀ r₁ : ComplexRationalPoint C σ) :
    ∃ (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U)
      (V : (complexFibre C σ).Opens) (hV : IsAffineOpen V)
      (qU : ComplexFibreAffinePoint C σ U) (qV : ComplexFibreAffinePoint C σ V)
      (eU : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ U) ℂ)
      (eV : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ V) ℂ)
      (sU : Γ(complexFibre C σ, U)) (sV : Γ(complexFibre C σ, V)),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ U qU = r₀ ∧
      ComplexFibreAffinePoint.toComplexRationalPoint C σ V qV = r₁ ∧
      qU ∈ eU.source ∧ qV ∈ eV.source ∧ eU qU = 0 ∧ eV qV = 0 ∧
      (∀ p, eU p = sectionEvaluation (complexFibreMap C σ) p sU -
        sectionEvaluation (complexFibreMap C σ) qU sU) ∧
      (∀ p, eV p = sectionEvaluation (complexFibreMap C σ) p sV -
        sectionEvaluation (complexFibreMap C σ) qV sV) ∧
      (∀ s : Γ(complexFibre C σ, U),
        AnalyticOnNhd ℂ (fun z => sectionEvaluation (complexFibreMap C σ) (eU.symm z) s)
          eU.target) ∧
      (∀ s : Γ(complexFibre C σ, V),
        AnalyticOnNhd ℂ (fun z => sectionEvaluation (complexFibreMap C σ) (eV.symm z) s)
          eV.target) ∧
      ∀ (pU : ComplexFibreAffinePoint C σ U) (pV : ComplexFibreAffinePoint C σ V),
        pU.1 ≫ U.ι = pV.1 ≫ V.ι → pU ∈ eU.source → pV ∈ eV.source →
        ∃ (W : (complexFibre C σ).Opens) (iU : W ≤ U) (iV : W ≤ V)
          (a : Γ(complexFibre C σ, U)) (b : Γ(complexFibre C σ, V))
          (hWU : W = (complexFibre C σ).basicOpen a)
          (hWV : W = (complexFibre C σ).basicOpen b)
          (q : ComplexFibreAffinePoint C σ W),
          mapOfLE (complexFibreMap C σ) iU q = pU ∧
          mapOfLE (complexFibreMap C σ) iV q = pV ∧
          (let hiU := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) hU a iU hWU
           let hiV := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ) hV b iV hWV
           let dU := restrictChart (complexFibreMap C σ) iU hiU q eU
           let dV := restrictChart (complexFibreMap C σ) iV hiV q eV
           q ∈ dU.source ∧ q ∈ dV.source ∧
           dU q ∈ (dU.symm.trans dV).source ∧
           (dU.symm.trans dV) (dU q) = dV q ∧
           AnalyticOnNhd ℂ (dU.symm.trans dV) (dU.symm.trans dV).source ∧
           AnalyticOnNhd ℂ (dU.symm.trans dV).symm (dU.symm.trans dV).target) := by
  obtain ⟨U, hU, qU, eU, sU, hqU, hsU, hzU, hcU, heU⟩ :=
    complexFibre_exists_affineRegularChart C σ hSmooth r₀
  obtain ⟨V, hV, qV, eV, sV, hqV, hsV, hzV, hcV, heV⟩ :=
    complexFibre_exists_affineRegularChart C σ hSmooth r₁
  refine ⟨U, hU, V, hV, qU, qV, eU, eV, sU, sV,
    hqU, hqV, hsU, hsV, hzU, hzV, hcU, hcV, heU, heV, ?_⟩
  intro pU pV hp hpU hpV
  exact exists_commonPrincipal_chartTransition (complexFibreMap C σ) hU hV eU eV sU sV
    (sectionEvaluation (complexFibreMap C σ) qU sU)
    (sectionEvaluation (complexFibreMap C σ) qV sV)
    hcU hcV heU heV pU pV hp hpU hpV

end ArithCoh.Archimedean
