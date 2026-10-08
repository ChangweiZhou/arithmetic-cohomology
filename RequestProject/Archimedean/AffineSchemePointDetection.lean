module

public import RequestProject.Archimedean.AffineSchemePoint
public import RequestProject.Archimedean.SmoothAlgebraPointDetection
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Genuine complex points detect regular functions on smooth affine opens

The scalar algebra is the existing structure morphism algebra. Smoothness
is derived from the actual scheme morphism, and the algebra-point/scheme-point
equivalence transfers Nullstellensatz detection to genuine point evaluation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
  (U : X.Opens) (hU : IsAffineOpen U)

include hU

/-- The actual section scalar algebra on an affine open of a smooth complex
scheme is smooth. -/
theorem affineSectionAlgebra_smooth [Smooth f] :
    letI := affineSectionAlgebra f U
    Algebra.Smooth ℂ Γ(X, U) := by
  change (affineSectionScalarMap f U).hom.Smooth
  exact (RingHom.Smooth.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.bijective).comp
      (f.smooth_appLE (isAffineOpen_top _) hU (by simp))

/-- Sections on an actual smooth affine complex open are separated by its
genuine `Spec ℂ` points. Reducedness and point detection are conclusions. -/
theorem affineSchemePoint_sectionEvaluation_injective [Smooth f] :
    Function.Injective (fun s : Γ(X, U) =>
      fun p : AffineSchemePoint f U => AffineSchemePoint.sectionEvaluation f p s) := by
  letI := affineSectionAlgebra f U
  letI := affineSectionAlgebra_smooth f U hU
  intro s t h
  apply smoothAlgebraPoints_evaluation_injective ℂ Γ(X, U)
  funext φ
  let x : AffineSectionComplexPoint f U := ⟨φ⟩
  let p := AffineSchemePoint.ofAffineComplexPoint f hU x
  have hp := congr_fun h p
  change AffineSchemePoint.sectionEvaluation f p s =
    AffineSchemePoint.sectionEvaluation f p t at hp
  rw [← AffineSchemePoint.toAffineComplexPoint_apply f hU,
    ← AffineSchemePoint.toAffineComplexPoint_apply f hU] at hp
  have he : AffineSchemePoint.toAffineComplexPoint f hU p = x :=
    (AffineSchemePoint.equivAffineComplexPoint f hU).apply_symm_apply x
  change φ s = φ t
  simpa only [he] using hp

end ArithCoh.Archimedean
