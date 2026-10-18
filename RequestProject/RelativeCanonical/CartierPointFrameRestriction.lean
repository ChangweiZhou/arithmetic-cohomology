import RequestProject.RelativeCanonical.GeometricComplexPointFrameRestriction
import RequestProject.RelativeCanonical.CartierGeometricPointFrame

/-! Restricting an original Cartier equation preserves its actual point-fibre
coordinate. Regularity and the smaller principal ideal equation are derived
from the original affine restriction; no frame compatibility is assumed. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U W : X.affineOpens) (hWU : W.1 ≤ U.1)
  (t : Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t})

include hI in
/-- The restricted original ideal has the restricted original equation. -/
theorem cartierIdeal_restricted_equation :
    I.ideal W = Ideal.span {X.presheaf.map (homOfLE hWU).op t} := by
  rw [← I.map_ideal hWU, hI, Ideal.map_span, Set.image_singleton]
  rfl

/-- The two actual kernel-sheaf sections coincide under the literal restriction. -/
theorem regularEquationSection_restrict :
    I.regularEquationSection W (X.presheaf.map (homOfLE hWU).op t)
      (cartierIdeal_restricted_equation I U W hWU t hI) =
    I.toModules.presheaf.map (homOfLE hWU).op (I.regularEquationSection U t hI) := by
  apply (I.toModulesSectionsEquiv W).injective
  apply Subtype.ext
  rw [I.toModulesSectionsEquiv_coe, I.toModulesSectionsEquiv_coe]
  change I.toModulesι.app W.1
    (I.regularEquationSection W (X.presheaf.map (homOfLE hWU).op t)
      (cartierIdeal_restricted_equation I U W hWU t hI)) = _
  rw [I.toModulesι_regularEquationSection, I.toModulesι_app_restrict,
    I.toModulesι_regularEquationSection]

/-- The actual ideal point-fibre coordinate is invariant under smaller-open
restriction of the original regular equation. -/
theorem cartierGeometricPointCoordinates_restrict
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : Set.range p ⊆ (W.1 : Set X)) (v : GeometricComplexPointFibre I.toModules p) :
    cartierGeometricPointCoordinates I U t ht hI p
      (fun x hx => hWU (hp hx)) v =
    cartierGeometricPointCoordinates I W
      (X.presheaf.map (homOfLE hWU).op t)
      (VasiuICM.affineRestriction_mem_nonZeroDivisors U W hWU ht)
      (cartierIdeal_restricted_equation I U W hWU t hI) p hp v := by
  have h := geometricComplexPointFibreCoordinates_restrict I.toModules p U.1 W.1 hWU
    (cartierPointLift U p (fun x hx => hWU (hp hx)))
    (cartierPointLift_fac U p (fun x hx => hWU (hp hx)))
    (cartierPointLift W p hp) (cartierPointLift_fac W p hp) hp
    (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI) v
  simpa only [cartierGeometricPointCoordinates, cartierRestrictionUnitIso,
    regularEquationSection_restrict I U W hWU t hI] using h

end ArithCoh.RelativeCanonical
