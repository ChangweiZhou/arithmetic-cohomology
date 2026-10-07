module

public import RequestProject.Archimedean.AffineSchemePoint
public import RequestProject.Archimedean.PresentationPointHomeomorph
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Finite presentations of the actual affine section algebra

For an affine open in a scheme locally of finite type over `Spec ℂ`, the
section algebra is finitely presented for the scalar map induced by that
same structure morphism. The resulting presentation has actual finite
`Fin`-indexed generators and relations. Smoothness is not needed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
  {U : X.Opens} [LocallyOfFiniteType f]

/-- Local finite type of the geometric map gives finite type of its actual section scalar map. -/
theorem affineSectionScalarMap_finiteType (hU : IsAffineOpen U) :
    (affineSectionScalarMap f U).hom.FiniteType := by
  haveI : LocallyOfFiniteType (Spec.map (affineSectionScalarMap f U)) := by
    rw [spec_affineSectionScalarMap f U hU]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance

/-- Since the actual base is the Noetherian field `ℂ`, the same scalar map is finitely presented. -/
theorem affineSectionScalarMap_finitePresentation (hU : IsAffineOpen U) :
    (affineSectionScalarMap f U).hom.FinitePresentation :=
  RingHom.FinitePresentation.of_finiteType.mp (affineSectionScalarMap_finiteType f hU)

/-- Finite presentation for precisely `affineSectionAlgebra f U`, not for an unrelated algebra. -/
theorem affineSection_finitePresentation (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra f U
    Algebra.FinitePresentation ℂ Γ(X, U) :=
  affineSectionScalarMap_finitePresentation f hU

/-- Number of generators of the chosen actual finite section-algebra presentation. -/
def affineSectionPresentationVars (hU : IsAffineOpen U) : ℕ :=
  letI := affineSectionAlgebra f U
  letI := affineSection_finitePresentation f hU
  Algebra.Presentation.ofFinitePresentationVars ℂ Γ(X, U)

/-- Number of relations of the chosen actual finite section-algebra presentation. -/
def affineSectionPresentationRels (hU : IsAffineOpen U) : ℕ :=
  letI := affineSectionAlgebra f U
  letI := affineSection_finitePresentation f hU
  Algebra.Presentation.ofFinitePresentationRels ℂ Γ(X, U)

/-- An actual finite presentation of the section algebra, derived from the geometric morphism. -/
def affineSectionPresentation (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra f U
    Algebra.Presentation ℂ Γ(X, U)
      (Fin (affineSectionPresentationVars f hU))
      (Fin (affineSectionPresentationRels f hU)) :=
  letI := affineSectionAlgebra f U
  letI := affineSection_finitePresentation f hU
  Algebra.Presentation.ofFinitePresentation ℂ Γ(X, U)

/-- Genuine points of the affine open are homeomorphic to the equations of its actual presentation. -/
def affineSchemePointPresentationHomeomorph (hU : IsAffineOpen U) :
    letI := affineSectionAlgebra f U
    AffineSchemePoint f U ≃ₜ PresentationZeroLocus (affineSectionPresentation f hU) :=
  letI := affineSectionAlgebra f U
  (AffineSchemePoint.homeomorphAffineComplexPoint f hU).trans
    (presentationPointHomeomorph (affineSectionPresentation f hU))

/-- These coordinates are actual evaluations of the chosen section generators. -/
theorem affineSchemePointPresentationHomeomorph_apply (hU : IsAffineOpen U)
    (p : AffineSchemePoint f U) (i : Fin (affineSectionPresentationVars f hU)) :
    letI := affineSectionAlgebra f U
    (affineSchemePointPresentationHomeomorph f hU p).val i =
      AffineSchemePoint.sectionEvaluation f p ((affineSectionPresentation f hU).val i) := by
  letI := affineSectionAlgebra f U
  change (presentationPointHomeomorph (affineSectionPresentation f hU)
    (AffineSchemePoint.toAffineComplexPoint f hU p)).val i = _
  rw [presentationPointHomeomorph_apply, AffineSchemePoint.toAffineComplexPoint_apply]

end ArithCoh.Archimedean
