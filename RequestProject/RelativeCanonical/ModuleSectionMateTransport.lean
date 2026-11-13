import RequestProject.RelativeCanonical.ModuleSectionMatePasting

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Transport the same section-pasting identity through genuine support data

SOURCE ONLY, UNCOMPILED. The generic input is an actual support isomorphism
and an actual coefficient isomorphism. The ordered caller constructs both.
No equality with a canonical mate, exactness or mate invertibility is assumed.
-/
noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

variable {X Y S B : Scheme.{u}}
  (s : B ⟶ Y) (π : Y ⟶ B) (q : S ⟶ X) (f : X ⟶ S)
  (j : X ⟶ Y) (b : S ⟶ B)
  (hs : s ≫ π = 𝟙 B) (hq : q ≫ f = 𝟙 S)
  (hπ : j ≫ π = f ≫ b) (h : b ≫ s = q ≫ j)

/-- Naturality transfers the literal canonical section-pasting identity to
an original supported carrier and an original coefficient comparison. -/
theorem moduleSquareComparison_section_pasting_transport
    {Q : Y.Modules} {L : B.Modules} {L' : S.Modules}
    (e : Q ≅ (Scheme.Modules.pushforward s).obj L)
    (r : (Scheme.Modules.pullback b).obj L ≅ L') :
    (moduleSquareComparison j π f b hπ).app Q ≫
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullback j).map e.hom ≫
          (moduleSquareComparison b s q j h).app L ≫
          (Scheme.Modules.pushforward q).map r.hom) ≫
      (moduleSectionPushforwardIso q f hq).hom.app L' =
    (Scheme.Modules.pullback b).map
        ((Scheme.Modules.pushforward π).map e.hom ≫
          (moduleSectionPushforwardIso s π hs).hom.app L) ≫ r.hom := by
  have hcq :
      (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pushforward q).map r.hom) ≫
        (moduleSectionPushforwardIso q f hq).hom.app L' =
      (moduleSectionPushforwardIso q f hq).hom.app
          ((Scheme.Modules.pullback b).obj L) ≫ r.hom := by
    simpa only [Functor.comp_map, Functor.id_map] using
      (moduleSectionPushforwardIso q f hq).hom.naturality r.hom
  calc
    _ = (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward π).map e.hom) ≫
        (moduleSquareComparison j π f b hπ).app ((Scheme.Modules.pushforward s).obj L) ≫
        (Scheme.Modules.pushforward f).map ((moduleSquareComparison b s q j h).app L) ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pushforward q).map r.hom) ≫
        (moduleSectionPushforwardIso q f hq).hom.app L' := by
      simp only [Functor.map_comp, Category.assoc]
      rw [← moduleSquareComparison_naturality_assoc]
    _ = (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward π).map e.hom) ≫
        (moduleSquareComparison j π f b hπ).app ((Scheme.Modules.pushforward s).obj L) ≫
        (Scheme.Modules.pushforward f).map ((moduleSquareComparison b s q j h).app L) ≫
        (moduleSectionPushforwardIso q f hq).hom.app ((Scheme.Modules.pullback b).obj L) ≫
        r.hom := by rw [hcq]
    _ = (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward π).map e.hom) ≫
        (Scheme.Modules.pullback b).map ((moduleSectionPushforwardIso s π hs).hom.app L) ≫
        r.hom := by
      simpa only [Category.assoc] using
        congrArg (fun z =>
          (Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward π).map e.hom) ≫
            z ≫ r.hom)
          (moduleSquareComparison_section_pasting s π q f j b hs hq hπ h L)
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end ArithCoh.RelativeCanonical
