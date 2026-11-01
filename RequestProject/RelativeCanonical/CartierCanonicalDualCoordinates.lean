import RequestProject.RelativeCanonical.CartierCanonicalDualPoint

/-! The actual canonical section of the dual ideal has the literal regular
Cartier equation as its coordinate. This is derived from the independently
constructed original ideal inclusion and evaluation-preserving comparison. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t})
  (hp : Set.range p ⊆ (U.1 : Set X))

/-- The original O(D) section has the original local equation as its
coordinate in the dual of the actual ideal frame, including on D itself. -/
theorem cartierCanonicalDualPoint_coordinates :
    geometricComplexPointDualFrameCoordinates I.toModules p U.1
      (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
      (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI)
      (cartierCanonicalDualPoint I p) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) := by
  let v := geometricComplexPointSection I.toModules p U.1 hp
    (I.regularEquationSection U t hI)
  have h := congrArg (fun f : Module.Dual ℂ (GeometricComplexPointFibre I.toModules p) => f v)
    (cartierCanonicalDualPoint_comparison I p U t ht hI hp)
  dsimp only at h
  rw [geometricComplexPointDualComparisonOfFrame_apply] at h
  change cartierGeometricPointCoordinates I U t ht hI p hp v * _ = _ at h
  rw [show cartierGeometricPointCoordinates I U t ht hI p hp v = 1 from
    cartierGeometricPointCoordinates_section I p U t ht hI hp, one_mul] at h
  exact h.trans (cartierGeometricPointInclusion_section I p U t hI hp)

end ArithCoh.RelativeCanonical
