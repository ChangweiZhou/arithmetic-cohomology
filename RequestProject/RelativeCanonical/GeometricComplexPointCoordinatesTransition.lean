import RequestProject.RelativeCanonical.GeometricComplexPointCoordinatesRestriction
import RequestProject.RelativeCanonical.GeometricComplexPointFrameEvaluation
import RequestProject.RelativeCanonical.SectionFrameTransitionCoefficient

/-!
# Whole-open point coordinates and the original section transition

The two coordinate equivalences remain defined on their entire frame opens.
Their comparison uses a genuine smaller overlap point and the literal
multiplier of the original generating sections. This is the coefficient
bridge consumed by the actual divisor-family analytic realization.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical

/-- The original section multiplier, evaluated through the same overlap
point, gives the change between the original whole-open fibre coordinates. -/
theorem geometricComplexPointFibreCoordinates_transition
    {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U V W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (hpV : pV ≫ V.ι = p)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X))
    (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (t : Γ(F, V)) (ht : Scheme.Modules.IsFrameOn t V)
    (k : Γ(X, W))
    (hk : F.presheaf.map (homOfLE hWV).op t =
      k • F.presheaf.map (homOfLE hWU).op s)
    (v : GeometricComplexPointFibre F p) :
    geometricComplexPointFibreCoordinates F p U pU hpU
        (sectionFrameRestrictionUnitIso F U s hs) v =
      ((W.topIso.inv ≫ pW.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom k) *
      geometricComplexPointFibreCoordinates F p V pV hpV
        (sectionFrameRestrictionUnitIso F V t ht) v := by
  let sW := F.presheaf.map (homOfLE hWU).op s
  let tW := F.presheaf.map (homOfLE hWV).op t
  have hsW : Scheme.Modules.IsFrameOn sW W := (hs.map (homOfLE hWU)).mono hWU
  have htW : Scheme.Modules.IsFrameOn tW W := (ht.map (homOfLE hWV)).mono hWV
  rw [geometricComplexPointFibreCoordinates_restrict F p U W hWU pU hpU pW hpW hp s hs,
    geometricComplexPointFibreCoordinates_restrict F p V W hWV pV hpV pW hpW hp t ht]
  have hc := sectionFrameRestriction_transition_coefficient F W sW tW hsW htW k hk ⊤
  have h := geometricComplexPointFibreCoordinates_change_evaluation F p W pW hpW
    (sectionFrameRestrictionUnitIso F W sW hsW)
    (sectionFrameRestrictionUnitIso F W tW htW) v
  rw [hc] at h
  have he :
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (pW.app ⊤ ((W.ι.appIso ⊤).hom
          (X.presheaf.map (homOfLE (W.ι_image_le ⊤)).op k))) =
      (W.topIso.inv ≫ pW.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom k := by
    have hm : X.presheaf.map (homOfLE (W.ι_image_le ⊤)).op = W.topIso.inv := by
      rw [Scheme.Opens.topIso_inv]
      exact congrArg X.presheaf.map (Subsingleton.elim _ _)
    have hΓ : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
      (Iso.inv_eq_inv (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ))
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm).2 rfl
    rw [← hm, hΓ]
    simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
    rfl
  exact h.trans (congrArg (fun z : ℂ => z *
    geometricComplexPointFibreCoordinates F p W pW hpW
      (sectionFrameRestrictionUnitIso F W tW htW) v) he)

end ArithCoh.RelativeCanonical
