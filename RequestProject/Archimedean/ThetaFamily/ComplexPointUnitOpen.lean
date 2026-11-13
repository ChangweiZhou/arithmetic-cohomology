import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorPointEvaluation

/-! A nonzero literal complex point evaluation lies in the original unit open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.ThetaFamily

/-- Actual global-section evaluation detects membership in the required
basic open, without an affine or coordinate replacement of the point. -/
theorem complexPoint_mem_basicOpen_of_ne {X : Scheme.{0}}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (H : Γ(X, ⊤))
    (hne : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q.appTop H) ≠ 0) :
    q default ∈ X.basicOpen H := by
  have hu : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q.appTop H)) :=
    isUnit_iff_ne_zero.mpr hne
  have hu' := hu.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hi : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q.appTop H)) = q.appTop H :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id _
  rw [hi] at hu'
  change default ∈ q ⁻¹ᵁ X.basicOpen H
  rw [Scheme.preimage_basicOpen_top,
    (Spec (CommRingCat.of ℂ)).basicOpen_of_isUnit hu']
  trivial

end ArithCoh.Archimedean.ThetaFamily
