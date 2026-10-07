module

public import RequestProject.Archimedean.AffineSchemePoint
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth presentations of actual affine section algebras

Smooth relative dimension supplies an affine neighborhood with a genuine
submersive presentation. The scalar map below is exactly the map induced by
the given structure morphism to `Spec ℂ`, including the `ΓSpecIso` transport.
No assertion about a previously chosen finite presentation is made.

This module uses only the evaluation topology already constructed on each
selected affine open. It does not install a topology on global rational
points or assert analytic openness of affine-open inclusions.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- The actual section algebra on a suitable affine neighborhood is standard
smooth of the prescribed relative dimension. -/
theorem exists_affineSection_standardSmoothOfRelativeDimension (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U), x ∈ U ∧
      (letI := affineSectionAlgebra f U
       Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(X, U)) := by
  obtain ⟨V, hV, U, hU, hx, e, hstandard⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := n) (f := f) x
  have hVtop : V = ⊤ := by
    apply le_antisymm le_top
    intro y _
    simpa only [Subsingleton.elim y (f x)] using e hx
  subst V
  refine ⟨U, hU, hx, ?_⟩
  letI := affineSectionAlgebra f U
  change RingHom.IsStandardSmoothOfRelativeDimension n (affineSectionScalarMap f U).hom
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right
    (f.appLE ⊤ U e).hom
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv hstandard

end ArithCoh.Archimedean
