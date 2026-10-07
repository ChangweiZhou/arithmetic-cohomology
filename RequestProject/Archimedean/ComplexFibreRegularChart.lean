module

public import RequestProject.Archimedean.ComplexFibreLocalChart
public import RequestProject.Archimedean.AffineChartCoordinate

/-!
# Actual complex-fibre charts retaining their forward regular coordinate

This strengthens the published affine-local existence endpoint in a new module.
The forward coordinate is proved to be an actual section evaluation minus its
value at the center. All inverse section evaluations remain analytic throughout
the open target. The generic-fibre smooth-relative-dimension-one hypothesis and
the scalar algebra coming from the actual complex-fibre map remain explicit.

No global complex-point topology, manifold, atlas gluing, analytic compactness,
Dolbeault/current complex, or spectral conclusion is asserted here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Each actual fibre point has a constructed affine chart with its actual regular coordinate. -/
theorem complexFibre_exists_affineRegularChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    ∃ (U : (complexFibre C σ).Opens) (_ : IsAffineOpen U)
      (q : ComplexFibreAffinePoint C σ U)
      (e : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ U) ℂ)
      (s : Γ(complexFibre C σ, U)),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ U q = p ∧
      q ∈ e.source ∧ e q = 0 ∧
      (∀ r : ComplexFibreAffinePoint C σ U,
        e r = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r s -
          AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) q s) ∧
      ∀ a : Γ(complexFibre C σ, U),
        AnalyticOnNhd ℂ
          (fun z => AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) (e.symm z) a)
          e.target := by
  classical
  obtain ⟨U, hU, q, hq, hP⟩ :=
    complexFibre_exists_affinePoint_submersivePresentation C σ hSmooth p
  letI := affineSectionAlgebra (complexFibreMap C σ) U
  obtain ⟨ι, ρ, hρ, hι, P, hdim⟩ := hP
  letI : Finite ρ := hρ
  letI : Finite ι := hι
  letI : Fintype ρ := Fintype.ofFinite ρ
  letI : Fintype ι := Fintype.ofFinite ι
  let x : Γ(complexFibre C σ, U) →ₐ[ℂ] ℂ :=
    (AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ) hU q).toAlgHom
  let H := AffineSchemePoint.homeomorphAffineComplexPoint (complexFibreMap C σ) hU
  let c := presentationAffinePointLineChart P x hdim
  let e : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ U) ℂ :=
    H.transOpenPartialHomeomorph c
  let s : Γ(complexFibre C σ, U) := presentationLineCoordinateSection P hdim
  refine ⟨U, hU, q, e, s, hq, ?_, ?_, ?_, ?_⟩
  · change (⟨x⟩ : AffineComplexPoint Γ(complexFibre C σ, U)) ∈ c.source
    exact presentationAffinePointLineChart_center_mem_source P x hdim
  · change c ⟨x⟩ = 0
    exact presentationAffinePointLineChart_center P x hdim
  · intro r
    change c (H r) = _
    rw [presentationAffinePointLineChart_apply]
    change AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ) hU r s -
      AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ) hU q s = _
    rw [AffineSchemePoint.toAffineComplexPoint_apply,
      AffineSchemePoint.toAffineComplexPoint_apply]
  · intro a
    have heval :
        (fun z : ℂ => AffineSchemePoint.sectionEvaluation
          (complexFibreMap C σ) (e.symm z) a) =
        (fun z : ℂ => c.symm z a) := by
      funext z
      rw [← AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ) hU]
      change (H (H.symm (c.symm z))) a = c.symm z a
      rw [H.apply_symm_apply]
    rw [heval]
    exact analyticOnNhd_presentationAffinePointLineChart_symm_eval P x hdim a

end ArithCoh.Archimedean
