import RequestProject.RelativeCanonical.MateCancellation
import RequestProject.RelativeCanonical.ModuleSquareConjugation

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Section pasting for the original canonical module comparison

SOURCE ONLY, UNCOMPILED, NOT ACCEPTED. No line, exactness, flatness,
cohomology, epimorphism, or IsIso hypothesis is used. Both comparison
components in the endpoint are the literal accepted canonical mates.

The proof takes the second mate, where composition and identity
pushforward maps have their actual pointwise descriptions. It then uses
the adjunction hom-set equivalence to return to the unchanged comparison.
All equality transports remain in the maps until the final presheaf
functoriality calculation; they are never silently replaced by identities.
-/

noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y S B : Scheme.{u}}

/-- Cancellation by an actual section, using the original composition,
congruence, and identity pushforward isomorphisms, in that order. -/
def moduleSectionPushforwardIso {V W : Scheme.{u}}
    (s : V ⟶ W) (p : W ⟶ V) (hs : s ≫ p = 𝟙 V) :
    Scheme.Modules.pushforward s ⋙ Scheme.Modules.pushforward p ≅ 𝟭 V.Modules :=
  Scheme.Modules.pushforwardComp s p ≪≫
    Scheme.Modules.pushforwardCongr hs ≪≫
    Scheme.Modules.pushforwardId V

variable (s : B ⟶ Y) (π : Y ⟶ B) (q : S ⟶ X) (f : X ⟶ S)
  (j : X ⟶ Y) (b : S ⟶ B)
  (hs : s ≫ π = 𝟙 B) (hq : q ≫ f = 𝟙 S)
  (hπ : j ≫ π = f ≫ b) (h : b ≫ s = q ≫ j)

/-- The covariant pasted square normalizes by the two actual section
identities. This is proved on original module sections, retaining all
congruence transports and using only presheaf functoriality. -/
theorem moduleSectionPushforward_pasting (M : S.Modules) :
    (TwoSquare.vComp
        (moduleSquarePushforwardIso b s q j h).hom
        (moduleSquarePushforwardIso j π f b hπ).hom).app M ≫
      (Scheme.Modules.pushforward b).map
        ((moduleSectionPushforwardIso q f hq).hom.app M) =
    (moduleSectionPushforwardIso s π hs).hom.app
      ((Scheme.Modules.pushforward b).obj M) := by
  apply Scheme.Modules.hom_ext
  intro U
  simp only [TwoSquare.vComp_app, moduleSquarePushforwardIso,
    moduleSectionPushforwardIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.comp_obj, Functor.comp_map,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardId_hom_app_app,
    Scheme.Modules.pushforward_obj_presheaf_map,
    eqToHom_map, eqToHom_op, Category.id_comp, Category.comp_id,
    ← Functor.map_comp, eqToHom_trans]

/-- The second mate of the horizontally pasted original comparison is the
vertically pasted actual covariant square. This is Mathlib mate pasting,
not a redefinition or replacement of either canonical comparison. -/
theorem moduleSectionComparison_secondMate :
    CategoryTheory.mateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (TwoSquare.hComp
        (moduleSquareComparison b s q j h)
        (moduleSquareComparison j π f b hπ)) =
    TwoSquare.vComp
      (moduleSquarePushforwardIso b s q j h).hom
      (moduleSquarePushforwardIso j π f b hπ).hom := by
  rw [CategoryTheory.mateEquiv_vcomp
      (Scheme.Modules.pullbackPushforwardAdjunction b)
      (Scheme.Modules.pullbackPushforwardAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction b),
    moduleSquareComparison_secondMate, moduleSquareComparison_secondMate]

/-- Exact generic section-pasting endpoint for the SAME canonical mates:
βπ(s_*L) ≫ f_*(τs(L)) ≫ cq(b*L) = b*(cs(L)).
There are no line, exactness, flatness, or mate-invertibility premises. -/
theorem moduleSquareComparison_section_pasting (L : B.Modules) :
    (moduleSquareComparison j π f b hπ).app
        ((Scheme.Modules.pushforward s).obj L) ≫
      (Scheme.Modules.pushforward f).map
        ((moduleSquareComparison b s q j h).app L) ≫
      (moduleSectionPushforwardIso q f hq).hom.app
        ((Scheme.Modules.pullback b).obj L) =
    (Scheme.Modules.pullback b).map
      ((moduleSectionPushforwardIso s π hs).hom.app L) := by
  have hn := mateEquiv_cancel
    (Scheme.Modules.pullbackPushforwardAdjunction b)
    (TwoSquare.hComp
      (moduleSquareComparison b s q j h)
      (moduleSquareComparison j π f b hπ))
    (moduleSectionPushforwardIso s π hs).hom
    (moduleSectionPushforwardIso q f hq).hom
    (fun M => by
      rw [moduleSectionComparison_secondMate]
      exact moduleSectionPushforward_pasting s π q f j b hs hq hπ h M) L
  simpa only [TwoSquare.hComp_app, Category.assoc] using hn

end ArithCoh.RelativeCanonical
