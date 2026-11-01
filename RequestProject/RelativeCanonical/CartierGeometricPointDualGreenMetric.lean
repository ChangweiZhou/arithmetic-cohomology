import RequestProject.RelativeCanonical.CartierCanonicalDualCoordinates
import RequestProject.RelativeCanonical.CartierPointInclusionCoordinates
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-!
# The genuine original O(D) point-fibre Green-dual metric

The line is the original `dual I.toModules`, not a separately chosen
scalar line.  The canonical section is the already constructed GLOBAL
`cartierCanonicalDualPoint`, obtained by pulling back the original ideal
inclusion.  Its coefficient was independently established in
`cartierCanonicalDualPoint_coordinates`.

Given a positive Cartier/Green norm coefficient H for the original ideal
fibre (norm = |coordinate| / H), the dual Hermitian core has norm
|dual-coordinate| * H.  Its original canonical-section norm therefore is
the literal Cartier equation evaluation times H.

The actual global Green specialization and overlap-smooth metric descent
are performed at the analytic curve layer; no global metric is asserted here.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- The genuine dual-sheaf point-fibre coordinate of the original
Cartier generator, already supplied by the constructed sheaf dual frame. -/
def cartierGeometricPointDualCoordinates :
    GeometricComplexPointFibre (dual I.toModules) p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointDualFrameCoordinates I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (I.regularEquationSection U t hI)
    (I.isFrameOn_regularEquationSection U ht hI)

/-- Hermitian dual of the original Cartier ideal metric with coefficient H.
The reciprocal is forced by duality, not separately selected. -/
def cartierGeometricPointDualHermitianCore
    (H : ℝ) (hH : 0 < H) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre (dual I.toModules) p) :=
  geometricFibreWeightedHermitianCore (dual I.toModules) p
    (cartierGeometricPointDualCoordinates I U t ht hI p hp)
    H⁻¹ (inv_pos.mpr hH)

/-- The genuinely constructed O(D) dual fibre norm multiplies
its original dual coordinate by the Cartier Green coefficient. -/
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

/-- The norm of the ORIGINAL GLOBAL canonical O(D) section on its
actual dual point pullback, using the previously proved Cartesian
equation coefficient.  In particular it vanishes on the original
Cartier divisor, rather than on an invented coordinate zero. -/
theorem cartierGeometricPointCanonicalSection_norm
    (H : ℝ) (hH : 0 < H) :
    letI := cartierGeometricPointDualHermitianCore I U t ht hI p hp H hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre (dual I.toModules) p) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierCanonicalDualPoint I p‖ =
      ‖cartierPointEquationEvaluation U p hp t‖ * H := by
  rw [cartierGeometricPointDualHermitianCore_norm I U t ht hI p hp H hH]
  have hc := cartierCanonicalDualPoint_coordinates I p U t ht hI hp
  change cartierGeometricPointDualCoordinates I U t ht hI p hp
      (cartierCanonicalDualPoint I p) =
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
          (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) at hc
  rw [hc]
  exact congrArg (fun z : ℂ => ‖z‖ * H)
    (cartierPointEquationEvaluation_eq_appLE U p hp t).symm

end ArithCoh.RelativeCanonical
