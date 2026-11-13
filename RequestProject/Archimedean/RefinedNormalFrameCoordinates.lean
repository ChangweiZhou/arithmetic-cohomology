import RequestProject.Archimedean.RefinedOriginalFrameCoordinates
import RequestProject.RelativeCanonical.OriginalPullbackTopSection

/-!
# Coordinates of the actual refined original normal frame

The common section is formed before choosing either original chart.  Both
normal coordinates are evaluated on that same section, through the actual
adjunction unit and the canonical unit comparison.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {ι : Type} (U : ι → Y.Opens) (g : ChartCocycle U)

/-- The actual chart coordinate along a specified geometric factorization. -/
def factoredChartProjection (f : X ⟶ Y) (k : ι)
    (a : X ⟶ (U k).toScheme) (h : f = a ≫ (U k).ι) :
    (Scheme.Modules.pullback f).obj (chartModule U g) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h).hom.app (chartModule U g) ≫
    pullbackRestrictedProjection (U k) a (chartModule U g) (chartRestrictIso g k).hom

/-- There is no scalar correction from the equality of the actual
factorizations. -/
theorem factoredChartProjection_sectionTop (f : X ⟶ Y) (k : ι)
    (a : X ⟶ (U k).toScheme) (h : f = a ≫ (U k).ι)
    (W : Y.Opens) (hW : W ≤ U k) (hTop : ⊤ ≤ f ⁻¹ᵁ W)
    (s : ChartSec U g W) :
    (factoredChartProjection U g f k a h).app ⊤
      (pullbackSectionTop f (chartModule U g) W hTop s) =
    f.appLE W ⊤ hTop (chartSections g k hW s) := by
  subst f
  simpa only [factoredChartProjection, Scheme.Modules.pullbackCongr,
    eqToIso_refl, Iso.refl_hom, Category.id_comp] using
    pullbackRestrictedChart_sectionTop U g k a W hW hTop s

end ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (T : CommRingCat.{0})
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  a ≫ (conormalCover C k).ι)

/-- The existing refined normal frame factors through the common original
pullback and the actual coordinate of its original determinant cocycle. -/
theorem refinedNormalFrame_hom_factorization :
    (refinedNormalFrame C σ T j k a h).hom =
      (refinedOriginalPullbackIso C σ T j (arithmeticNormalDeterminant C)).hom ≫
        factoredChartProjection (conormalCover C)
          (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
          (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) k a h := by
  simp only [refinedNormalFrame, refinedOriginalRestrictionIso,
    refinedOriginalPullbackIso, factoredChartProjection,
    pullbackRestrictedProjection, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- The actual refined normal coordinate of the single common original
section is the literal ring pullback of its original cocycle coordinate. -/
theorem refinedNormalFrame_coordinate_sectionTop
    (W : C.X.Opens) (hW : W ≤ conormalCover C k)
    (hTop : ⊤ ≤ (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (s : Γ(arithmeticNormalDeterminant C, W)) :
    (refinedNormalFrame C σ T j k a h).hom.app ⊤
      ((refinedOriginalPullbackIso C σ T j (arithmeticNormalDeterminant C)).inv.app ⊤
        (pullbackSectionTop
          (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)
          (arithmeticNormalDeterminant C) W hTop s)) =
    (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ).appLE W ⊤ hTop
      (chartSections
        (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k hW s) := by
  have hc :
      (refinedOriginalPullbackIso C σ T j (arithmeticNormalDeterminant C)).inv ≫
        (refinedNormalFrame C σ T j k a h).hom =
      factoredChartProjection (conormalCover C)
        (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) k a h := by
    rw [refinedNormalFrame_hom_factorization]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have he := congrArg
    (fun q => q.app ⊤
      (pullbackSectionTop
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)
        (arithmeticNormalDeterminant C) W hTop s)) hc
  have hu := factoredChartProjection_sectionTop (conormalCover C)
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
    (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) k a h W hW hTop s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at he hu ⊢
  exact he.trans hu

end ArithCoh.Archimedean
