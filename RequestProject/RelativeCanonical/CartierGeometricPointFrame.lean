import RequestProject.RelativeCanonical.SectionFrameIso
import RequestProject.RelativeCanonical.GeometricComplexPointFibre
import RequestProject.Vasiu.IdealSheafModuleFrames

/-!
# Original Cartier equations frame the original geometric point fibre

The ideal module is the actual kernel sheaf. The frame comes from its literal
regular equation, using its proved generating-section property on all subopens.
The point factorization is constructed by the original open immersion. In
particular the ideal fibre is not identified with the value of the equation
in the residue field, which vanishes at a point of the divisor.

Source preparation only until its bounded check succeeds.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})

/-- A literal regular equation produces a frame of the actual ideal sheaf. -/
def cartierRestrictionUnitIso :
    I.toModules.restrict U.1.ι ≅ SheafOfModules.unit U.1.toScheme.ringCatSheaf :=
  sectionFrameRestrictionUnitIso I.toModules U.1
    (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI)

variable (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- The point factorization through the actual open is constructed, not supplied. -/
def cartierPointLift : Spec (CommRingCat.of ℂ) ⟶ U.1.toScheme :=
  IsOpenImmersion.lift U.1.ι p (by simpa using hp)

@[simp]
theorem cartierPointLift_fac : cartierPointLift U p hp ≫ U.1.ι = p :=
  IsOpenImmersion.lift_fac _ _ _

/-- Scalar coordinates on the actual pullback of the original Cartier ideal. -/
def cartierGeometricPointCoordinates : GeometricComplexPointFibre I.toModules p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (cartierRestrictionUnitIso I U t ht hI)

/-- The generator of the original ideal fibre is nonzero, even at the divisor. -/
theorem cartierGeometricPointCoordinates_generator_ne_zero :
    (cartierGeometricPointCoordinates I U t ht hI p hp).symm 1 ≠ 0 := by
  intro h
  have hone := congrArg (cartierGeometricPointCoordinates I U t ht hI p hp) h
  exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using hone)

end ArithCoh.RelativeCanonical
