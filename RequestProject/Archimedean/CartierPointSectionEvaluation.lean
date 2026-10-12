import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import RequestProject.Archimedean.AffineSchemePoint

/-! Identify the actual Cartier point-fibre multiplier with the independently
defined affine section evaluator used by the analytic chart. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- The two official global-section inverses agree by uniqueness of inverses. -/
theorem complexGammaSpecIso_hom_eq_globalSectionsIso_inv :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
  have hi : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := rfl
  apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).1
  rw [Iso.hom_inv_id, hi, Iso.inv_hom_id]

/-- The literal frame coefficient at a scheme point is the same evaluator
used by the principal analytic charts. -/
theorem cartierPointEquationEvaluation_eq_sectionEvaluation
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (U : X.affineOpens) (q : AffineSchemePoint f U.1)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : Set.range p ⊆ (U.1 : Set X)) (hq : q.val ≫ U.1.ι = p)
    (u : Γ(X, U.1)) :
    cartierPointEquationEvaluation U p hp u =
      AffineSchemePoint.sectionEvaluation f q u := by
  have hlift : cartierPointLift U p hp = q.val := by
    apply (cancel_mono U.1.ι).1
    exact (cartierPointLift_fac U p hp).trans hq.symm
  unfold cartierPointEquationEvaluation AffineSchemePoint.sectionEvaluation
  rw [hlift]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    (q.val.app ⊤ ((U.1.ι.appIso ⊤).hom
      (X.presheaf.map (homOfLE (U.1.ι_image_le ⊤)).op u))) =
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (q.val.app ⊤ (U.1.topIso.inv u))
  rw [complexGammaSpecIso_hom_eq_globalSectionsIso_inv]
  congr 2
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
  rfl

end ArithCoh.Archimedean
