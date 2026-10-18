import RequestProject.RelativeCanonical.OriginalRestrictionFramePullback
import RequestProject.ProjectiveTwists.FiniteChartGluing

/-!
# Literal pullback of the original chart-glued line coordinates

These formulas apply to the actual `chartRestrictIso`, and in particular to
`normalDeterminantCocycle`.  The coordinate change uses the cocycle as given:
`a_k = g_kl * a_l`, with no further inversion.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {ι : Type} (U : ι → Y.Opens)
variable (g : ChartCocycle U)

/-- The original restriction frame, applied to the original restriction of
an actual section, is exactly the structure-sheaf pullback of its chart
coordinate. This is the actual `chartRestrictIso`, not a chosen frame. -/
theorem chartRestrictIso_restrict_unit_section (k : ι)
    (W : Y.Opens) (hW : W ≤ U k) (s : ChartSec U g W) :
    (chartRestrictIso g k).hom.app ((U k).ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictAdjunction (U k).ι).unit.app
        (chartModule U g)).app W s) =
    (U k).ι.app W (chartSections g k hW s) := by
  change ((U k).ι.appIso ((U k).ι ⁻¹ᵁ W)).hom
    (chartSections g k _
      (chartRes ((U k).ι.image_preimage_le W) s)) = _
  rw [chartSections_res g k hW ((U k).ι.image_preimage_le W)]
  have hs := congrArg
    (fun p : Γ(Y, W) ⟶ Γ(Y, (U k).ι ''ᵁ ((U k).ι ⁻¹ᵁ W)) =>
      p (chartSections g k hW s))
    ((U k).ι.app_appIso_inv W)
  have hs' := congrArg
    (fun r => ((U k).ι.appIso ((U k).ι ⁻¹ᵁ W)).hom r) hs
  simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using hs'.symm

/-- The actual pulled-back chart frame evaluates on the global adjunction
unit by the literal scalar map of the composite scheme morphism. -/
theorem pullbackRestrictedChart_unit_section (k : ι)
    (a : X ⟶ (U k).toScheme) (W : Y.Opens) (hW : W ≤ U k)
    (s : ChartSec U g W) :
    (pullbackRestrictedProjection (U k) a (chartModule U g)
      (chartRestrictIso g k).hom).app ((a ≫ (U k).ι) ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (a ≫ (U k).ι)).unit.app (chartModule U g)).app W s) =
    (a ≫ (U k).ι).app W (chartSections g k hW s) := by
  have h := congrArg
    (fun q : chartModule U g ⟶
      (Scheme.Modules.pushforward (a ≫ (U k).ι)).obj
        (SheafOfModules.unit X.ringCatSheaf) => q.app W s)
    (pullbackRestrictedProjection_unit (U k) a (chartModule U g)
      (chartRestrictIso g k).hom)
  change _ = a.app ((U k).ι ⁻¹ᵁ W)
    ((chartRestrictIso g k).hom.app ((U k).ι ⁻¹ᵁ W)
      (((Scheme.Modules.restrictAdjunction (U k).ι).unit.app
        (chartModule U g)).app W s)) at h
  rw [chartRestrictIso_restrict_unit_section U g k W hW s] at h
  simpa only [Scheme.Hom.comp_app, ConcreteCategory.comp_apply] using h

/-- At the overlap, the actual original `l`-generator has `k`-coordinate
`g_kl`, while its `l`-coordinate is one. -/
theorem chartSections_other_generator (k l : ι) :
    chartSections g k (inf_le_left : U k ⊓ U l ≤ U k)
      ((chartSections g l (inf_le_right : U k ⊓ U l ≤ U l)).symm 1) =
    g.transition k l := by
  rw [chartSections_transition g k l le_rfl]
  simp only [resO_refl, LinearEquiv.apply_symm_apply, mul_one]

end ArithCoh.RelativeCanonical
