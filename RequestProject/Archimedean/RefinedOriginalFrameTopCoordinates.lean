import RequestProject.Archimedean.RefinedOriginalFrameCoordinates
import RequestProject.RelativeCanonical.OriginalPullbackTopSection

/-! One common original section on an actual refined complex chart, with
its actual conormal coordinates on the full affine source. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (T : CommRingCat.{0})
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]

/-- This actual pulled original section is independent of every original
frame and every affine polynomial-conormal receiver. -/
def refinedOriginalSectionTop (M : C.X.Modules) (W : C.X.Opens)
    (hTop : ⊤ ≤ (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (s : Γ(M, W)) : Γ((complexLine C.toProjectiveFlatRelativeCurve σ M).restrict j, ⊤) :=
  (refinedOriginalPullbackIso C σ T j M).inv.app ⊤
    (pullbackSectionTop (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) M W hTop s)

/-- The literal original-section scalar map on the full affine source. -/
def refinedOriginalScalarMap (W : C.X.Opens)
    (hTop : ⊤ ≤ (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W) :
    Γ(C.X, W) ⟶ T :=
  (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ).appLE W ⊤ hTop ≫
    (Scheme.ΓSpecIso T).hom

/-- Every actual refined conormal frame reads the same common section by
literal scalar pullback of its original arithmetic coordinates. -/
theorem refinedConormalFrame_coordinate_sectionTop
    (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
    (h : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
    (W : C.X.Opens) (hW : W ≤ conormalCover C k)
    (hTop : ⊤ ≤ (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (s : Γ(immersionConormalSheaf C.embedding, W)) (r : Fin C.codimension) :
    ((refinedConormalFrame C σ T j k a h).hom ≫
      freeSheafProjection (Spec T).ringCatSheaf C.codimension r).app ⊤
        (refinedOriginalSectionTop C σ T j (immersionConormalSheaf C.embedding) W hTop s) =
      (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ).appLE W ⊤ hTop
        ((conormalCoordinates C k).e W hW s r) := by
  let q := (refinedOriginalPullbackIso C σ T j
    (immersionConormalSheaf C.embedding)).inv ≫
      (refinedConormalFrame C σ T j k a h).hom ≫
      freeSheafProjection (Spec T).ringCatSheaf C.codimension r
  have hc : q.app
      ((j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app
          (immersionConormalSheaf C.embedding)).app W s) =
      (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ).app W
        ((conormalCoordinates C k).e W hW s r) := by
    simpa only [q, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
      refinedConormalFrame_coordinate_unit C σ T j k a h W hW s r
  have hq := pullbackProjection_sectionTop_scalar
    (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)
    (immersionConormalSheaf C.embedding) q W hTop s
    ((conormalCoordinates C k).e W hW s r) hc
  simpa only [q, refinedOriginalSectionTop, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] using hq

end ArithCoh.Archimedean
