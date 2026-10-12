import RequestProject.RelativeCanonical.GeometricComplexPointDualMorphism
import RequestProject.RelativeCanonical.CartierPointInclusionCoordinates
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-!
# The original O(D) fibre and its canonical section

For a regular Cartier ideal I, O(D) is the actual dual sheaf
`dual I.toModules`.  Its canonical section is the local-Hom section induced
by the *original inclusion* I -> O_X.  No chosen scalar replaces this section.

The dual point-fibre coordinate and metric are obtained from the original
Cartier equation frame.  Their canonical-section norm is calculated by the
literal original equation evaluation, including at the divisor.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- The dual of the genuine original ideal fibre, expressed through the
original Cartier generator and not an independently chosen scalar line. -/
def cartierGeometricPointDualCoordinates :
    GeometricComplexPointFibre (dual I.toModules) p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointDualFrameCoordinates I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (I.regularEquationSection U t hI)
    (I.isFrameOn_regularEquationSection U ht hI)

/-- Original canonical section of O(D) at an actual complex point: the
point pullback of the sheaf morphism I -> O_X. -/
def cartierGeometricPointCanonicalSection :
    GeometricComplexPointFibre (dual I.toModules) p :=
  geometricComplexPointSection (dual I.toModules) p U.1 hp
    (originalModuleHomSection I.toModulesι U.1)

/-- The canonical O(D) section has exactly the original Cartier equation
as its coordinate.  This holds even at the zero of the section. -/
theorem cartierGeometricPointCanonicalSection_coordinates :
    cartierGeometricPointDualCoordinates I U t ht hI p hp
      (cartierGeometricPointCanonicalSection I U p hp) =
      cartierPointEquationEvaluation U p hp t := by
  let s := I.regularEquationSection U t hI
  let hs := I.isFrameOn_regularEquationSection U ht hI
  let e := geometricComplexPointSection I.toModules p U.1 hp s
  have hm :
      geometricComplexPointDualComparisonOfFrame I.toModules p U.1
        (cartierPointLift U p hp) (cartierPointLift_fac U p hp) s hs
        (cartierGeometricPointCanonicalSection I U p hp) =
        cartierGeometricPointInclusion I p := by
    exact geometricComplexPointDualComparisonOfFrame_morphism I.toModules p U.1
      (cartierPointLift U p hp) (cartierPointLift_fac U p hp) hp
      s hs I.toModulesι
  have h := congrArg
    (fun f : Module.Dual ℂ (GeometricComplexPointFibre I.toModules p) => f e) hm
  rw [geometricComplexPointDualComparisonOfFrame_apply] at h
  change cartierGeometricPointCoordinates I U t ht hI p hp e *
      cartierGeometricPointDualCoordinates I U t ht hI p hp
        (cartierGeometricPointCanonicalSection I U p hp) =
      cartierGeometricPointInclusion I p e at h
  rw [cartierGeometricPointCoordinates_section I p U t ht hI hp, one_mul,
    cartierGeometricPointInclusion_section I p U t hI hp] at h
  exact h.trans (cartierPointEquationEvaluation_eq_appLE U p hp t).symm

/-- The metric on the genuine original dual sheaf fibre is the Hermitian
dual of the Cartier ideal's reciprocal-Green frame metric.  Its weight is
the reciprocal of the positive ideal-fibre weight, not another arbitrary
metric or another carrier. -/
def cartierGeometricPointDualHermitianCore
    (H : ℝ) (hH : 0 < H) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre (dual I.toModules) p) :=
  geometricFibreWeightedHermitianCore (dual I.toModules) p
    (cartierGeometricPointDualCoordinates I U t ht hI p hp)
    H⁻¹ (inv_pos.mpr hH)

/-- The original dual fibre has precisely the expected dual norm: its
coordinate is multiplied by the Green coefficient H, not divided by H. -/
theorem cartierGeometricPointDualHermitianCore_norm
    (H : ℝ) (hH : 0 < H)
    (v : GeometricComplexPointFibre (dual I.toModules) p) :
    letI := cartierGeometricPointDualHermitianCore I U t ht hI p hp H hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre (dual I.toModules) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖cartierGeometricPointDualCoordinates I U t ht hI p hp v‖ * H := by
  simpa only [div_inv_eq_mul] using
    (geometricFibreWeightedHermitianCore_norm (dual I.toModules) p
      (cartierGeometricPointDualCoordinates I U t ht hI p hp)
      H⁻¹ (inv_pos.mpr hH) v)

/-- The O(D) canonical section's actual Hermitian norm is equation times
dual coefficient, so it can be identified with the original Green function. -/
theorem cartierGeometricPointCanonicalSection_norm
    (H : ℝ) (hH : 0 < H) :
    letI := cartierGeometricPointDualHermitianCore I U t ht hI p hp H hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre (dual I.toModules) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierGeometricPointCanonicalSection I U p hp‖ =
      ‖cartierPointEquationEvaluation U p hp t‖ * H := by
  rw [cartierGeometricPointDualHermitianCore_norm I U t ht hI p hp H hH,
    cartierGeometricPointCanonicalSection_coordinates I U t ht hI p hp]

end ArithCoh.RelativeCanonical
