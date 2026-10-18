import RequestProject.RelativeCanonical.OriginalNormalChartPullback

/-!
# One actual global pullback section on an overlap

The section is obtained from the actual pullback adjunction unit followed by
restriction to the full source. Equality transports of factorizations are
normalized here once. No basis or coordinate compatibility is supplied.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}}

/-- Pull the actual section on `W` to the full source of a morphism whose
image is contained in `W`, using the actual pullback adjunction unit. -/
def pullbackSectionTop (f : X ⟶ Y) (M : Y.Modules) (W : Y.Opens)
    (hW : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(M, W)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hW).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s)

/-- The same global section is obtained through an equal factorization. -/
theorem pullbackSectionTop_congr {f f' : X ⟶ Y} (h : f = f')
    (M : Y.Modules) (W : Y.Opens) (hW : ⊤ ≤ f ⁻¹ᵁ W)
    (hW' : ⊤ ≤ f' ⁻¹ᵁ W) (s : Γ(M, W)) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤
      (pullbackSectionTop f M W hW s) = pullbackSectionTop f' M W hW' s := by
  subst f'
  rfl

/-- Any actual sheaf morphism acts on this global section by restricting
its action on the adjunction-unit section. -/
theorem pullbackProjection_sectionTop (f : X ⟶ Y) (M : Y.Modules)
    {N : X.Modules} (q : (Scheme.Modules.pullback f).obj M ⟶ N)
    (W : Y.Opens) (hW : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(M, W)) :
    q.app ⊤ (pullbackSectionTop f M W hW s) =
      N.presheaf.map (homOfLE hW).op
        (q.app (f ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s)) := by
  exact congrArg
    (fun z => z (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s))
    (q.mapPresheaf.naturality (homOfLE hW).op)

/-- Restricting an actual coordinate value gives exactly `appLE` of its
original scalar, not an independently chosen coefficient map. -/
theorem pullbackProjection_sectionTop_scalar (f : X ⟶ Y) (M : Y.Modules)
    (q : (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (W : Y.Opens) (hW : ⊤ ≤ f ⁻¹ᵁ W) (s : Γ(M, W)) (c : Γ(Y, W))
    (hc : q.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s) =
        f.app W c) :
    q.app ⊤ (pullbackSectionTop f M W hW s) = f.appLE W ⊤ hW c := by
  rw [pullbackProjection_sectionTop, hc]
  rfl

/-- The scalar map attached to an actual morphism into `W` is precisely the
standard open-section isomorphism followed by its global-sections map. -/
theorem factoredPullback_appLE_top (W : Y.Opens) (b : X ⟶ W.toScheme)
    (hW : ⊤ ≤ (b ≫ W.ι) ⁻¹ᵁ W) :
    (b ≫ W.ι).appLE W ⊤ hW = W.topIso.inv ≫ b.appTop := by
  have hι : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    change Y.presheaf.map _ = Y.presheaf.map _
    exact congrArg Y.presheaf.map (Subsingleton.elim _ _)
  calc
    (b ≫ W.ι).appLE W ⊤ hW =
      W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ b.appLE ⊤ ⊤ le_rfl :=
        (Scheme.Hom.appLE_comp_appLE b W.ι W ⊤ ⊤ W.ι_preimage_self.ge le_rfl).symm
    _ = W.topIso.inv ≫ b.appTop := by
      rw [hι]
      congr 1
      change b.app ⊤ ≫ X.presheaf.map (𝟙 _) = b.app ⊤
      rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Specialization to the actual glued-line chart frame on the full source. -/
theorem pullbackRestrictedChart_sectionTop {ι : Type} (U : ι → Y.Opens)
    (g : ChartCocycle U) (k : ι) (a : X ⟶ (U k).toScheme)
    (W : Y.Opens) (hW : W ≤ U k) (hTop : ⊤ ≤ (a ≫ (U k).ι) ⁻¹ᵁ W)
    (s : ChartSec U g W) :
    (pullbackRestrictedProjection (U k) a (chartModule U g)
      (chartRestrictIso g k).hom).app ⊤
      (pullbackSectionTop (a ≫ (U k).ι) (chartModule U g) W hTop s) =
    (a ≫ (U k).ι).appLE W ⊤ hTop (chartSections g k hW s) :=
  pullbackProjection_sectionTop_scalar (a ≫ (U k).ι) (chartModule U g)
    (pullbackRestrictedProjection (U k) a (chartModule U g) (chartRestrictIso g k).hom)
    W hTop s (chartSections g k hW s)
    (pullbackRestrictedChart_unit_section U g k a W hW s)

end ArithCoh.RelativeCanonical
