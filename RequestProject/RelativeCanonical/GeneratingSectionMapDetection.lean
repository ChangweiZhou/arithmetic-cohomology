import RequestProject.RelativeCanonical.GeneratingSectionLineCoordinates

/-!
# Detect equality of ACTUAL module SHEAF morphisms on genuine generating sections

An equality of line-bundle objects is not an equality of
maps into the same ideal module. The remaining original
Faltings universal-double map problem needs to show
two actual morphisms from ID.toModules to I1.toModules
are THE SAME, not merely that their domains are
isomorphic line bundles.

This file constructs the required GENERAL MAP DETECTOR.
Suppose U_i is a proven actual open cover of a scheme,
and each given s_i∈Γ(F,U_i) is a proven IsFrameOn,
so on every subopen it generates the genuine module
sheaf F, with uniqueness of scalar coefficient.

Then for any actual module-sheaf morphisms f,g:F→G,
EQUALITY OF THEIR VALUES on just these literal
generating sections s_i implies f=g as global
morphisms. The proof:

* restrict any x∈Γ(F,W) to W∩U_i;
* use the ACTUAL sheaf-frame surjectivity to write its
  restriction as r_i·s_i|_(W∩U_i);
* use the genuine O-linearity and naturality of f,g;
* glue equality of the G-images using the actual
  TopCat.Sheaf.eq_of_locally_eq' separatedness proof.

No synthetic equality-of-ranks argument or line-class
comparison enters this criterion.

Applying it to the already built original double
ideal generating sections t1*t2 will reduce the last
M2a-2 source equality to one literal local frame value
calculation on the original universal Cartier atlas.
Source-only; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.RelativeCanonical

/-- Two ACTUAL morphisms of O_X-module SHEAVES are equal
when they agree on a proven generating section at
every index of a genuine open cover. This detects
map coherence, not just equality of Picard classes. -/
theorem sheafHom_eq_of_cover_generators
    {X : Scheme.{0}} {F G : X.Modules}
    {ι : Type} (U : ι → X.Opens)
    (hCover : (⨆ i, U i) = ⊤)
    (s : ∀ i, Γ(F,U i))
    (hFrame : ∀ i, Scheme.Modules.IsFrameOn (s i) (U i))
    (f g : F ⟶ G)
    (hfg : ∀ i, f.app (U i) (s i) = g.app (U i) (s i)) :
    f = g := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  have hSubcover : W ≤ ⨆ i, W ⊓ U i := by
    simp_rw [inf_comm W]
    rw [← iSup_inf_eq, hCover, top_inf_eq]
  apply TopCat.Sheaf.eq_of_locally_eq'
    ⟨G.presheaf,G.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left)
    hSubcover _ _ (fun i => ?_)
  have hfW :
      f.app (W ⊓ U i) (F.presheaf.map (homOfLE inf_le_left).op x) =
        G.presheaf.map (homOfLE inf_le_left).op (f.app W x) := by
    simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using
      ConcreteCategory.congr_hom
        ((Scheme.Modules.Hom.mapPresheaf f).naturality (homOfLE
          (inf_le_left : W ⊓ U i ≤ W)).op) x
  have hgW :
      g.app (W ⊓ U i) (F.presheaf.map (homOfLE inf_le_left).op x) =
        G.presheaf.map (homOfLE inf_le_left).op (g.app W x) := by
    simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using
      ConcreteCategory.congr_hom
        ((Scheme.Modules.Hom.mapPresheaf g).naturality (homOfLE
          (inf_le_left : W ⊓ U i ≤ W)).op) x
  change G.presheaf.map (homOfLE inf_le_left).op (f.app W x) =
    G.presheaf.map (homOfLE inf_le_left).op (g.app W x)
  rw [← hfW, ← hgW]
  obtain ⟨r,hr⟩ := ((hFrame i)
    (inf_le_right : W ⊓ U i ≤ U i)
    (inf_le_right : W ⊓ U i ≤ U i)).2
    (F.presheaf.map (homOfLE inf_le_left).op x)
  rw [← hr, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul]
  have hfU :
      f.app (W ⊓ U i) (F.presheaf.map (homOfLE inf_le_right).op (s i)) =
        G.presheaf.map (homOfLE inf_le_right).op (f.app (U i) (s i)) := by
    simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using
      ConcreteCategory.congr_hom
        ((Scheme.Modules.Hom.mapPresheaf f).naturality (homOfLE
          (inf_le_right : W ⊓ U i ≤ U i)).op) (s i)
  have hgU :
      g.app (W ⊓ U i) (F.presheaf.map (homOfLE inf_le_right).op (s i)) =
        G.presheaf.map (homOfLE inf_le_right).op (g.app (U i) (s i)) := by
    simpa only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] using
      ConcreteCategory.congr_hom
        ((Scheme.Modules.Hom.mapPresheaf g).naturality (homOfLE
          (inf_le_right : W ⊓ U i ≤ U i)).op) (s i)
  rw [hfU, hgU, hfg i]

end ArithCoh.RelativeCanonical
