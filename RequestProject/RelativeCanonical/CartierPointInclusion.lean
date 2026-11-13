import RequestProject.RelativeCanonical.GeometricComplexPointFunctional
import RequestProject.RelativeCanonical.CartierGeometricPointFrame
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates

/-! The original ideal inclusion induces a canonical scalar functional on its
actual point fibre. The literal regular-equation formula is derived from the
original section and adjunction unit. This is the off-divisor norm input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)

/-- The genuine inclusion, rather than a chosen local scalar coordinate. -/
def cartierGeometricPointInclusion : GeometricComplexPointFibre I.toModules p →ₗ[ℂ] ℂ :=
  geometricComplexPointFunctional I.toModules p I.toModulesι

variable (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : I.ideal U = Ideal.span {t})
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- The original regular equation is the unit vector of its genuine fibre frame. -/
theorem cartierGeometricPointCoordinates_section :
    cartierGeometricPointCoordinates I U t ht hI p hp
      (geometricComplexPointSection I.toModules p U.1 hp
        (I.regularEquationSection U t hI)) = 1 := by
  exact geometricComplexPointFibreCoordinates_section I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp) hp
    (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI)

/-- Literal original-section formula for the ideal inclusion at the point. -/
theorem cartierGeometricPointInclusion_section :
    cartierGeometricPointInclusion I p
      (geometricComplexPointSection I.toModules p U.1 hp
        (I.regularEquationSection U t hI)) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) := by
  rw [cartierGeometricPointInclusion, geometricComplexPointFunctional_section,
    I.toModulesι_regularEquationSection]

/-- The scalar formula is proved for every element of the original fibre. -/
theorem cartierGeometricPointInclusion_eq
    (v : GeometricComplexPointFibre I.toModules p) :
    cartierGeometricPointInclusion I p v =
      ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t)) *
      cartierGeometricPointCoordinates I U t ht hI p hp v := by
  let c := cartierGeometricPointCoordinates I U t ht hI p hp
  let s := geometricComplexPointSection I.toModules p U.1 hp
    (I.regularEquationSection U t hI)
  have hs : c s = 1 := cartierGeometricPointCoordinates_section I p U t ht hI hp
  have hv : v = c v • s := by
    apply c.injective
    rw [map_smul, hs, smul_eq_mul, mul_one]
  calc
    cartierGeometricPointInclusion I p v =
        cartierGeometricPointInclusion I p (c v • s) := congrArg _ hv
    _ = c v * cartierGeometricPointInclusion I p s := by rw [map_smul, smul_eq_mul]
    _ = _ := by
      rw [show cartierGeometricPointInclusion I p s = _ from
        cartierGeometricPointInclusion_section I p U t hI hp]
      exact mul_comm _ _

end ArithCoh.RelativeCanonical
