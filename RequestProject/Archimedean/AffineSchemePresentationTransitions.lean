module

public import RequestProject.Archimedean.AffineSchemePresentationChart
public import RequestProject.Archimedean.CommonPrincipalChartTransition

/-!
# Common-principal compatibility for arbitrary actual presentation-built charts

The affine opens, presentations, and chart centers are independent. Their
section scalar maps are fixed by the same actual structure morphism. A supplied
genuine point in both sources determines a common principal refinement with a
nonempty complex transition domain and analytic forward and inverse maps.

All analytic chart hypotheses of the generic compatibility theorem are
discharged here by the actual constructed charts. No global point topology,
full global overlap, or atlas gluing is asserted.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {X : Scheme} {U V : X.Opens}
variable (f : X ⟶ Spec (CommRingCat.of ℂ))
variable {ι ρ κ τ : Type*}
variable [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]
variable [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]

/-- Arbitrary two actual presentation-built affine charts are locally compatible at every
genuine common source point, without any unproved analytic compatibility hypothesis. -/
theorem exists_commonPrincipal_presentationChartTransition
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (Q : AffineSectionSubmersivePresentation f V κ τ)
    (qU : AffineSchemePoint f U) (qV : AffineSchemePoint f V)
    (hP : letI := affineSectionAlgebra f U; P.dimension = 1)
    (hQ : letI := affineSectionAlgebra f V; Q.dimension = 1)
    (pU : AffineSchemePoint f U) (pV : AffineSchemePoint f V)
    (hp : pU.1 ≫ U.ι = pV.1 ≫ V.ι)
    (hpU : pU ∈ (affineSchemePresentationLineChart f hU P qU hP).source)
    (hpV : pV ∈ (affineSchemePresentationLineChart f hV Q qV hQ).source) :
    let eU := affineSchemePresentationLineChart f hU P qU hP
    let eV := affineSchemePresentationLineChart f hV Q qV hQ
    ∃ (W : X.Opens) (iU : W ≤ U) (iV : W ≤ V)
      (a : Γ(X, U)) (b : Γ(X, V))
      (hWU : W = X.basicOpen a) (hWV : W = X.basicOpen b)
      (q : AffineSchemePoint f W),
      mapOfLE f iU q = pU ∧ mapOfLE f iV q = pV ∧
      (let hiU := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hU a iU hWU
       let hiV := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hV b iV hWV
       let dU := restrictChart f iU hiU q eU
       let dV := restrictChart f iV hiV q eV
       q ∈ dU.source ∧ q ∈ dV.source ∧
       dU q ∈ (dU.symm.trans dV).source ∧
       (dU.symm.trans dV) (dU q) = dV q ∧
       AnalyticOnNhd ℂ (dU.symm.trans dV) (dU.symm.trans dV).source ∧
       AnalyticOnNhd ℂ (dU.symm.trans dV).symm (dU.symm.trans dV).target) := by
  dsimp only
  exact exists_commonPrincipal_chartTransition f hU hV
    (affineSchemePresentationLineChart f hU P qU hP)
    (affineSchemePresentationLineChart f hV Q qV hQ)
    (affineSchemePresentationCoordinate f P hP) (affineSchemePresentationCoordinate f Q hQ)
    (sectionEvaluation f qU (affineSchemePresentationCoordinate f P hP))
    (sectionEvaluation f qV (affineSchemePresentationCoordinate f Q hQ))
    (affineSchemePresentationLineChart_apply f hU P qU hP)
    (affineSchemePresentationLineChart_apply f hV Q qV hQ)
    (analyticOnNhd_affineSchemePresentationLineChart_symm_eval f hU P qU hP)
    (analyticOnNhd_affineSchemePresentationLineChart_symm_eval f hV Q qV hQ)
    pU pV hp hpU hpV

end ArithCoh.Archimedean
