import RequestProject.Archimedean.RefinedOriginalConormalFrames
import RequestProject.RelativeCanonical.OriginalRestrictionFrameCoordinatePullback

/-! Coordinate normalization on the actual refined complex-fibre chart.
All frames here are the existing original equation frames, transported by
the actual geometric factorization and canonical pullback comparisons. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {M : Y.Modules} {U : Y.Opens}

/-- The actual original frame along a specified geometric factorization. -/
def factoredOriginalPullbackFrame (f : X ⟶ Y) (a : X ⟶ U.toScheme)
    (h : f = a ≫ U.ι) {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n)) :
    (Scheme.Modules.pullback f).obj M ≅ SheafOfModules.free (R := X.ringCatSheaf) (Fin n) :=
  (Scheme.Modules.pullbackCongr h).app M ≪≫ originalRestrictionPullbackFrame a t

/-- The geometric equality introduces no extra scalar in any coordinate. -/
theorem factoredOriginalPullbackFrame_coordinate_unit
    (f : X ⟶ Y) (a : X ⟶ U.toScheme) (h : f = a ≫ U.ι) {n : ℕ}
    (t : M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (W : Y.Opens) (hW : W ≤ U) (s : Γ(M, W)) (r : Fin n) :
    ((factoredOriginalPullbackFrame f a h t).hom ≫
      freeSheafProjection X.ringCatSheaf n r).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s) =
      f.app W ((moduleRankFrameOfRestrictionIso t).e W hW s r) := by
  subst f
  simpa only [factoredOriginalPullbackFrame, Scheme.Modules.pullbackCongr,
    eqToIso_refl, Iso.refl_hom, Iso.trans_hom, Category.id_comp] using
    originalRestrictionPullbackFrame_coordinate_unit a t W hW s r

end ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (T : CommRingCat.{0})
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]

/-- The common pullback comparison before choosing an original conormal
chart. This is the same initial comparison in every refined frame. -/
def refinedOriginalPullbackIso (M : C.X.Modules) :
    (complexLine C.toProjectiveFlatRelativeCurve σ M).restrict j ≅
      (Scheme.Modules.pullback
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)).obj M :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app
      (complexLine C.toProjectiveFlatRelativeCurve σ M) ≪≫
    (Scheme.Modules.pullbackComp j
      (complexFibreι C.toProjectiveFlatRelativeCurve σ)).app M

variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  a ≫ (conormalCover C k).ι)

/-- Factor the already existing refined conormal frame through its common
global pullback, without changing the frame. -/
theorem refinedConormalFrame_hom_factorization :
    (refinedConormalFrame C σ T j k a h).hom =
      (refinedOriginalPullbackIso C σ T j (immersionConormalSheaf C.embedding)).hom ≫
        (factoredOriginalPullbackFrame
          (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) a h
          (arithmeticConormalFrame C k)).hom := by
  simp only [refinedConormalFrame, refinedOriginalRestrictionIso,
    refinedOriginalPullbackIso, factoredOriginalPullbackFrame,
    originalRestrictionPullbackFrame, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Each actual refined conormal coordinate on the common original unit
section is the literal pullback of its original arithmetic coordinate. -/
theorem refinedConormalFrame_coordinate_unit
    (W : C.X.Opens) (hW : W ≤ conormalCover C k)
    (s : Γ(immersionConormalSheaf C.embedding, W)) (r : Fin C.codimension) :
    ((refinedConormalFrame C σ T j k a h).hom ≫
      freeSheafProjection (Spec T).ringCatSheaf C.codimension r).app
        ((j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
        ((refinedOriginalPullbackIso C σ T j
          (immersionConormalSheaf C.embedding)).inv.app
            ((j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app
              (immersionConormalSheaf C.embedding)).app W s)) =
      (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ).app W
        ((conormalCoordinates C k).e W hW s r) := by
  have hc :
      (refinedOriginalPullbackIso C σ T j (immersionConormalSheaf C.embedding)).inv ≫
        (refinedConormalFrame C σ T j k a h).hom ≫
          freeSheafProjection (Spec T).ringCatSheaf C.codimension r =
      (factoredOriginalPullbackFrame
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) a h
        (arithmeticConormalFrame C k)).hom ≫
          freeSheafProjection (Spec T).ringCatSheaf C.codimension r := by
    rw [refinedConormalFrame_hom_factorization]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have he := congrArg
    (fun q => q.app ((j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app
          (immersionConormalSheaf C.embedding)).app W s)) hc
  have hu := factoredOriginalPullbackFrame_coordinate_unit
    (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) a h
      (arithmeticConormalFrame C k) W hW s r
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at he hu ⊢
  simpa only [conormalCoordinates] using he.trans hu

end ArithCoh.Archimedean
