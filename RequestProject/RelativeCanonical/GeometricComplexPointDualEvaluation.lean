import RequestProject.RelativeCanonical.GeometricComplexPointDualFrame
import RequestProject.RelativeCanonical.GeometricComplexPointSectionScalar

/-! The frame comparison preserves the independently defined evaluation of
original dual-sheaf sections on original module sections. The right side uses
literal sheaf evaluation and the original scheme point, not frame coordinates. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hpU : Set.range p ⊆ (U : Set X))
  (ξ : Γ(F, U)) (hξ : IsFrameOn ξ U)

include hξ in
/-- All sections on a framed open are multiples of that original frame. -/
theorem originalFrame_exists_scalar (s : Γ(F, U)) :
    ∃ a : Γ(X, U), a • ξ = s := by
  obtain ⟨a, ha⟩ := (hξ.bijective (le_refl U) (le_refl U)).surjective s
  have hid : F.presheaf.map (homOfLE (le_refl U)).op ξ = ξ := by
    change F.presheaf.map (𝟙 (op U)) ξ = ξ
    exact ConcreteCategory.congr_hom (F.presheaf.map_id (op U)) ξ
  exact ⟨a, by simpa only [hid] using ha⟩

/-- Evaluation commutes with the actual point-pullback comparison on every
pair of original local sections, not only on the chosen generators. -/
theorem geometricComplexPointDualComparisonOfFrame_sections
    (f : Γ(dual F, U)) (s : Γ(F, U)) :
    geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ
      (geometricComplexPointSection (dual F) p U hpU f)
      (geometricComplexPointSection F p U hpU s) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U ⊤ (fun x _ => hpU ⟨x, rfl⟩) (localHomEval f s)) := by
  obtain ⟨a, ha⟩ := originalFrame_exists_scalar F U ξ hξ s
  obtain ⟨b, hb⟩ := originalFrame_exists_scalar (dual F) U
    (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ) f
  rw [← ha, ← hb]
  rw [geometricComplexPointSection_smul, geometricComplexPointSection_smul]
  rw [(geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ).map_smul]
  rw [LinearMap.smul_apply,
    (geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ
      (geometricComplexPointSection (dual F) p U hpU (dualFrame ξ hξ))).map_smul,
    geometricComplexPointDualComparisonOfFrame_generators]
  rw [localHomEval_smul,
    (localHomEval (dualFrame ξ hξ)).map_smul, dualFrame_eval_frame]
  change
    ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U ⊤ (fun x _ => hpU ⟨x, rfl⟩) b)) *
      (((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (p.appLE U ⊤ (fun x _ => hpU ⟨x, rfl⟩) a)) * 1) =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U ⊤ (fun x _ => hpU ⟨x, rfl⟩) (b * (a * 1)))
  rw [mul_one, mul_one, map_mul, map_mul]

end ArithCoh.RelativeCanonical
