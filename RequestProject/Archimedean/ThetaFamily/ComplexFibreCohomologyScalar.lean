import RequestProject.Archimedean.AffineSchemePoint
import RequestProject.BaseLinear.SchemeActionCore
import RequestProject.Archimedean.ThetaFamily.OrderedHeadFiveTermCarriers

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The original cohomology scalar on the complex fibre

The structure-map scalar used by projective cohomology and the actual
section scalar used by the ordered insertion row coincide. The proof only
removes the identity restriction on the top open; it changes neither the
cohomology carrier nor its complex scalar action.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

/-- Top-open restriction identifies the two literal structure-map scalars. -/
theorem baseHom_eq_affineSectionScalarMap_top {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) :
    baseHom f = (affineSectionScalarMap f ⊤).hom := by
  have h : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    exact Scheme.Hom.appLE_eq_app f
  unfold baseHom affineSectionScalarMap
  rw [h]
  rfl

/-- The named scalar of the original ordered row is the actual baseHom. -/
theorem orderedHeadFibreScalar_eq_baseHom
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    orderedHeadFibreScalar C σ = baseHom (complexFibreMap C σ) := by
  exact (baseHom_eq_affineSectionScalarMap_top (complexFibreMap C σ)).symm

end ArithCoh.Archimedean.ThetaFamily
