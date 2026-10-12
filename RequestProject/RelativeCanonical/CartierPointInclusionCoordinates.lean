import RequestProject.RelativeCanonical.CartierPointInclusion
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange

/-! The scalar of the original ideal inclusion is the same literal evaluator
as in the original Cartier frame-transition law. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (U : X.affineOpens)
  (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : Set.range p ⊆ (U.1 : Set X))

/-- Direct point evaluation and the retained open-lift evaluation agree. -/
theorem cartierPointEquationEvaluation_eq_appLE (t : Γ(X, U.1)) :
    cartierPointEquationEvaluation U p hp t =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) := by
  have htop : U.1.topIso.inv = U.1.ι.appLE U.1 ⊤ (by
      intro x hx
      exact x.property) := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
    rfl
  have hcomp : U.1.topIso.inv ≫ (cartierPointLift U p hp).appTop =
      p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) := by
    rw [htop]
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [cartierPointLift_fac]
    rfl
  unfold cartierPointEquationEvaluation
  have hs : (U.1.ι.appIso ⊤).hom
      (X.presheaf.map (homOfLE (U.1.ι_image_le ⊤)).op t) = U.1.topIso.inv t := by
    simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
    rfl
  rw [hs]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((U.1.topIso.inv ≫ (cartierPointLift U p hp).appTop) t) = _
  rw [hcomp]

/-- The canonical original ideal inclusion is equation evaluation times the
original point-fibre coordinate, with the same evaluator as frame changes. -/
theorem cartierGeometricPointInclusion_eq_evaluation (I : X.IdealSheafData)
    (t : Γ(X, U.1)) (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t})
    (v : GeometricComplexPointFibre I.toModules p) :
    cartierGeometricPointInclusion I p v =
      cartierPointEquationEvaluation U p hp t *
        cartierGeometricPointCoordinates I U t ht hI p hp v := by
  rw [cartierPointEquationEvaluation_eq_appLE]
  exact cartierGeometricPointInclusion_eq I p U t ht hI hp v

end ArithCoh.RelativeCanonical
