module

public import RequestProject.Archimedean.AlgebraicFibres
public import RequestProject.Archimedean.AffineSectionPresentation

/-!
# The affine point bridge on the constructed complex fibres

The geometric morphism in this module is exactly `complexFibreMap C σ`.
Its previously proved algebraic properness supplies local finite type, hence
finite presentations and affine analytic point topologies. No new smoothness
hypothesis is needed for this bridge. No analytic compactness, atlas, or line
bundle analytification is inferred here. The existing coefficient pullbacks
and trace conventions are unchanged.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Local finite type of the same actual complex fibre follows from its proved properness. -/
theorem complexFibreMap_locallyOfFiniteType : LocallyOfFiniteType (complexFibreMap C σ) := by
  haveI := complexFibreMap_isProper C σ
  infer_instance

local instance : LocallyOfFiniteType (complexFibreMap C σ) :=
  complexFibreMap_locallyOfFiniteType C σ

variable (U : (complexFibre C σ).Opens)

/-- Genuine complex points of an open in the constructed complex fibre. -/
abbrev ComplexFibreAffinePoint := AffineSchemePoint (complexFibreMap C σ) U

/-- Inclusion into the existing actual complex-rational-point type. -/
def ComplexFibreAffinePoint.toComplexRationalPoint (p : ComplexFibreAffinePoint C σ U) :
    ComplexRationalPoint C σ :=
  ⟨p.1 ≫ U.ι, by simpa only [Category.assoc] using p.2⟩

/-- Open inclusion does not identify distinct scheme-valued points. -/
theorem ComplexFibreAffinePoint.toComplexRationalPoint_injective :
    Function.Injective (ComplexFibreAffinePoint.toComplexRationalPoint C σ U) := by
  intro p q h
  apply Subtype.ext
  apply (cancel_mono U.ι).1
  exact congrArg Subtype.val h

/-- Finite presentation is established for the actual fibre section algebra and scalar map. -/
theorem complexFibreAffineSections_finitePresentation (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra (complexFibreMap C σ) U
    Algebra.FinitePresentation ℂ Γ(complexFibre C σ, U) :=
  affineSection_finitePresentation (complexFibreMap C σ) hU

/-- The finite equations come from an actual presentation of the actual fibre sections. -/
def complexFibreAffinePresentation (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra (complexFibreMap C σ) U
    Algebra.Presentation ℂ Γ(complexFibre C σ, U)
      (Fin (affineSectionPresentationVars (complexFibreMap C σ) hU))
      (Fin (affineSectionPresentationRels (complexFibreMap C σ) hU)) :=
  affineSectionPresentation (complexFibreMap C σ) hU

/-- The genuine affine fibre points carry the topology of their actual polynomial equations. -/
def complexFibreAffinePointHomeomorph (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra (complexFibreMap C σ) U
    ComplexFibreAffinePoint C σ U ≃ₜ
      PresentationZeroLocus (complexFibreAffinePresentation C σ U hU) :=
  affineSchemePointPresentationHomeomorph (complexFibreMap C σ) hU

/-- Polynomial coordinates evaluate the chosen actual sections of this complex fibre. -/
theorem complexFibreAffinePointHomeomorph_apply (hU : IsAffineOpen U)
    (p : ComplexFibreAffinePoint C σ U)
    (i : Fin (affineSectionPresentationVars (complexFibreMap C σ) hU)) :
    letI := affineSectionAlgebra (complexFibreMap C σ) U
    (complexFibreAffinePointHomeomorph C σ U hU p).val i =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) p
        ((complexFibreAffinePresentation C σ U hU).val i) :=
  affineSchemePointPresentationHomeomorph_apply (complexFibreMap C σ) hU p i

end ArithCoh.Archimedean
