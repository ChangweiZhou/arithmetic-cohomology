module

public import RequestProject.Archimedean.AffineChartCoordinate
public import RequestProject.Archimedean.AffineSchemePoint

/-!
# Named presentation-built charts on actual affine scheme points

The presentation is of the actual section ring with precisely the scalar map
induced by the given geometric morphism. The chart, its forward regular section,
and every analytic inverse evaluation are constructed from that presentation.
No analytic chart properties are accepted as inputs.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens)

/-- An actual submersive section presentation, with the geometric scalar map fixed. -/
abbrev AffineSectionSubmersivePresentation (ι ρ : Type*) [Finite ρ] :=
  letI := affineSectionAlgebra f U
  Algebra.SubmersivePresentation ℂ Γ(X, U) ι ρ

variable {U} {ι ρ : Type*}
variable [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- The actual section giving the constructed affine scheme chart coordinate. -/
def affineSchemePresentationCoordinate (P : AffineSectionSubmersivePresentation f U ι ρ)
    (h : letI := affineSectionAlgebra f U; P.dimension = 1) : Γ(X, U) :=
  letI := affineSectionAlgebra f U
  presentationLineCoordinateSection P h

/-- The actual affine scheme chart transferred from its actual section-algebra presentation. -/
def affineSchemePresentationLineChart (hU : IsAffineOpen U)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (q0 : AffineSchemePoint f U) (h : letI := affineSectionAlgebra f U; P.dimension = 1) :
    OpenPartialHomeomorph (AffineSchemePoint f U) ℂ :=
  letI := affineSectionAlgebra f U
  (AffineSchemePoint.homeomorphAffineComplexPoint f hU).transOpenPartialHomeomorph
    (presentationAffinePointLineChart P (AffineSchemePoint.toAffineComplexPoint f hU q0).toAlgHom h)

/-- The named scheme chart has its derived actual regular-coordinate formula. -/
theorem affineSchemePresentationLineChart_apply (hU : IsAffineOpen U)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (q0 : AffineSchemePoint f U) (h : letI := affineSectionAlgebra f U; P.dimension = 1)
    (q : AffineSchemePoint f U) :
    affineSchemePresentationLineChart f hU P q0 h q =
      AffineSchemePoint.sectionEvaluation f q (affineSchemePresentationCoordinate f P h) -
        AffineSchemePoint.sectionEvaluation f q0 (affineSchemePresentationCoordinate f P h) := by
  letI := affineSectionAlgebra f U
  change presentationAffinePointLineChart P
    (AffineSchemePoint.toAffineComplexPoint f hU q0).toAlgHom h
    (AffineSchemePoint.toAffineComplexPoint f hU q) = _
  rw [presentationAffinePointLineChart_apply]
  change AffineSchemePoint.toAffineComplexPoint f hU q (presentationLineCoordinateSection P h) -
    AffineSchemePoint.toAffineComplexPoint f hU q0 (presentationLineCoordinateSection P h) = _
  simp only [AffineSchemePoint.toAffineComplexPoint_apply, affineSchemePresentationCoordinate]

theorem affineSchemePresentationLineChart_center_mem_source (hU : IsAffineOpen U)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (q0 : AffineSchemePoint f U) (h : letI := affineSectionAlgebra f U; P.dimension = 1) :
    q0 ∈ (affineSchemePresentationLineChart f hU P q0 h).source := by
  letI := affineSectionAlgebra f U
  exact presentationAffinePointLineChart_center_mem_source P
    (AffineSchemePoint.toAffineComplexPoint f hU q0).toAlgHom h

@[simp]
theorem affineSchemePresentationLineChart_center (hU : IsAffineOpen U)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (q0 : AffineSchemePoint f U) (h : letI := affineSectionAlgebra f U; P.dimension = 1) :
    affineSchemePresentationLineChart f hU P q0 h q0 = 0 := by
  rw [affineSchemePresentationLineChart_apply, sub_self]

/-- All inverse evaluations of the named actual chart are analytic on its whole target. -/
theorem analyticOnNhd_affineSchemePresentationLineChart_symm_eval (hU : IsAffineOpen U)
    (P : AffineSectionSubmersivePresentation f U ι ρ)
    (q0 : AffineSchemePoint f U) (h : letI := affineSectionAlgebra f U; P.dimension = 1)
    (s : Γ(X, U)) :
    AnalyticOnNhd ℂ
      (fun z => AffineSchemePoint.sectionEvaluation f
        ((affineSchemePresentationLineChart f hU P q0 h).symm z) s)
      (affineSchemePresentationLineChart f hU P q0 h).target := by
  letI := affineSectionAlgebra f U
  let H := AffineSchemePoint.homeomorphAffineComplexPoint f hU
  let c := presentationAffinePointLineChart P
    (AffineSchemePoint.toAffineComplexPoint f hU q0).toAlgHom h
  have heval :
      (fun z : ℂ => AffineSchemePoint.sectionEvaluation f
        ((affineSchemePresentationLineChart f hU P q0 h).symm z) s) =
      (fun z : ℂ => c.symm z s) := by
    funext z
    rw [← AffineSchemePoint.toAffineComplexPoint_apply f hU]
    change (H (H.symm (c.symm z))) s = c.symm z s
    rw [H.apply_symm_apply]
  rw [heval]
  exact analyticOnNhd_presentationAffinePointLineChart_symm_eval P
    (AffineSchemePoint.toAffineComplexPoint f hU q0).toAlgHom h s

end ArithCoh.Archimedean
