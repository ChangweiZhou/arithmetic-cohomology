module

public import RequestProject.Archimedean.ComplexFibreAffinePoints
public import RequestProject.Archimedean.SmoothAffinePointPresentation

/-!
# Smooth presentation neighborhoods on the actual complex fibre

The generic-fibre smooth-relative-dimension-one hypothesis is explicit.
Its checked base-change theorem supplies the smoothness of the same actual
complex fibre. Every genuine complex rational point then lifts to a selected
affine open whose actual section algebra has a finite submersive presentation
of dimension one.

The existing arbitrary finite presentations are unchanged. No smoothness is
inferred from S6 LCI, flatness, or properness. This theorem does not construct
a global analytic topology or prove affine-open overlap compatibility.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual affine-local submersive presentations at every genuine rational
point of the constructed complex fibre, under the explicit generic hypothesis. -/
theorem complexFibre_exists_affinePoint_submersivePresentation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    ∃ (U : (complexFibre C σ).Opens) (_ : IsAffineOpen U)
      (q : ComplexFibreAffinePoint C σ U),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ U q = p ∧
      (letI := affineSectionAlgebra (complexFibreMap C σ) U
       ∃ (ι ρ : Type) (_ : Finite ρ) (_ : Finite ι)
         (P : Algebra.SubmersivePresentation ℂ Γ(complexFibre C σ, U) ι ρ),
         P.dimension = 1) := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  obtain ⟨U, hU, q, hq, hP⟩ :=
    exists_affineSchemePoint_submersivePresentation (complexFibreMap C σ) 1 p.1 p.2
  refine ⟨U, hU, q, ?_, hP⟩
  apply Subtype.ext
  exact hq

end ArithCoh.Archimedean
