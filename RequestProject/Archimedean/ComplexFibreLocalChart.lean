module

public import RequestProject.Archimedean.ComplexFibreSmoothPresentation
public import RequestProject.Archimedean.PolynomialZeroLocusChart

/-!
# Actual affine-local complex charts on the constructed fibre

Under the explicit generic smooth-relative-dimension-one hypothesis, every
genuine complex rational point lifts to a selected affine open with a chart
into ℂ. Its source is open in that affine open's established section-evaluation
point topology. Its center is zero, and every actual regular-section evaluation
of its inverse is analytic throughout the open target.

The chart is constructed from the actual section algebra's submersive
presentation, the actual polynomial derivative, and the implicit-function
theorem. Neither a manifold nor a chart is supplied as an input.

Global complex-point topology, analytic openness of affine-open inclusions,
overlap compatibility, atlas gluing, and analytic compactness remain separate
obligations. This is not yet a global Dolbeault/current construction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- A one-complex-dimensional chart on an actual selected affine point space,
with genuine point factorization and analytic inverse section evaluations. -/
theorem complexFibre_exists_affineLocalChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    ∃ (U : (complexFibre C σ).Opens) (_ : IsAffineOpen U)
      (q : ComplexFibreAffinePoint C σ U)
      (e : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ U) ℂ),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ U q = p ∧
      q ∈ e.source ∧ e q = 0 ∧
      ∀ s : Γ(complexFibre C σ, U),
        AnalyticOnNhd ℂ
          (fun z => AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) (e.symm z) s)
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
  refine ⟨U, hU, q, e, hq, ?_, ?_, ?_⟩
  · change (⟨x⟩ : AffineComplexPoint Γ(complexFibre C σ, U)) ∈ c.source
    exact presentationAffinePointLineChart_center_mem_source P x hdim
  · change c ⟨x⟩ = 0
    exact presentationAffinePointLineChart_center P x hdim
  · intro s
    have heval :
        (fun z : ℂ => AffineSchemePoint.sectionEvaluation
          (complexFibreMap C σ) (e.symm z) s) =
        (fun z : ℂ => c.symm z s) := by
      funext z
      rw [← AffineSchemePoint.toAffineComplexPoint_apply (complexFibreMap C σ) hU]
      change (H (H.symm (c.symm z))) s = c.symm z s
      rw [H.apply_symm_apply]
    rw [heval]
    exact analyticOnNhd_presentationAffinePointLineChart_symm_eval P x hdim s

end ArithCoh.Archimedean
