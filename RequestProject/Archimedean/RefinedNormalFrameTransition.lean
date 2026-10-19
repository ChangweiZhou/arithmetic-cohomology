import RequestProject.Archimedean.RefinedNormalFrameCoordinates

/-!
# The actual original-normal coordinate transition on a refined overlap

The original `l`-generator is pulled back once using the common global
adjunction unit. Its two actual normal coordinates are computed, and the
full scalar transition follows from the existing rank-one isomorphism.
There is no extra freeness, basis, or scalar-compatibility hypothesis.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.RelativeCanonical

/-- An existing line trivialization and one normalized section determine
all coordinates. This elementary step adds no local-freeness premise. -/
theorem lineFrame_coordinate_of_generator {X : Scheme.{0}} {M : X.Modules}
    (e e' : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (w : Γ(M, ⊤)) (c : Γ(X, ⊤))
    (he : e.hom.app ⊤ w = c) (he' : e'.hom.app ⊤ w = (1 : Γ(X, ⊤)))
    (s : Γ(M, ⊤)) :
    e.hom.app ⊤ s = c * (show Γ(X, ⊤) from e'.hom.app ⊤ s) := by
  have hs : s = (show Γ(X, ⊤) from e'.hom.app ⊤ s) • w := by
    apply (CategoryTheory.ConcreteCategory.bijective_of_isIso (e'.hom.app ⊤)).1
    rw [Scheme.Modules.Hom.app_smul, he']
    change (show Γ(X, ⊤) from e'.hom.app ⊤ s) =
      (show Γ(X, ⊤) from e'.hom.app ⊤ s) * 1
    exact (mul_one _).symm
  calc
    e.hom.app ⊤ s = e.hom.app ⊤ ((show Γ(X, ⊤) from e'.hom.app ⊤ s) • w) := congrArg _ hs
    _ = (show Γ(X, ⊤) from e'.hom.app ⊤ s) • e.hom.app ⊤ w := Scheme.Modules.Hom.app_smul _ _ _
    _ = c * (show Γ(X, ⊤) from e'.hom.app ⊤ s) := by
      rw [he]
      change (show Γ(X, ⊤) from e'.hom.app ⊤ s) * c =
        c * (show Γ(X, ⊤) from e'.hom.app ⊤ s)
      exact mul_comm _ _

/-- A version of the literal scalar-map identity that accepts the shared
original morphism before choosing its overlap factorization. -/
theorem factoredPullback_appLE_top_of_eq {X Y : Scheme.{0}}
    (f : X ⟶ Y) (W : Y.Opens) (b : X ⟶ W.toScheme)
    (h : f = b ≫ W.ι) (hTop : ⊤ ≤ f ⁻¹ᵁ W) :
    f.appLE W ⊤ hTop = W.topIso.inv ≫ b.appTop := by
  subst f
  exact factoredPullback_appLE_top W b hTop

end ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (T : CommRingCat.{0})
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]
variable (k l : C.regularImmersion.ι)
variable (aₖ : Spec T ⟶ (conormalCover C k).toScheme)
variable (aₗ : Spec T ⟶ (conormalCover C l).toScheme)
variable (hₖ : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  aₖ ≫ (conormalCover C k).ι)
variable (hₗ : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  aₗ ≫ (conormalCover C l).ι)
variable (b : Spec T ⟶ (conormalCover C k ⊓ conormalCover C l).toScheme)
variable (hb : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  b ≫ (conormalCover C k ⊓ conormalCover C l).ι)

include hb in
/-- The two actual refined normal frames differ by the literal pullback
of the original normal cocycle, with its original orientation. -/
theorem refinedNormalFrame_transition
    (s : Γ((complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticNormalDeterminant C)).restrict j, ⊤)) :
    (refinedNormalFrame C σ T j k aₖ hₖ).hom.app ⊤ s =
      ((conormalCover C k ⊓ conormalCover C l).topIso.inv ≫ b.appTop)
        ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition k l) *
      (show Γ(Spec T, ⊤) from (refinedNormalFrame C σ T j l aₗ hₗ).hom.app ⊤ s) := by
  let W := conormalCover C k ⊓ conormalCover C l
  let g := normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)
  let α := j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ
  have hTop : ⊤ ≤ α ⁻¹ᵁ W := by
    change ⊤ ≤ (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W
    rw [hb, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
    exact le_rfl
  let sₗ : Γ(arithmeticNormalDeterminant C, W) :=
    (chartSections g l (inf_le_right : W ≤ conormalCover C l)).symm 1
  let w := (refinedOriginalPullbackIso C σ T j (arithmeticNormalDeterminant C)).inv.app ⊤
    (pullbackSectionTop α (arithmeticNormalDeterminant C) W hTop sₗ)
  have hl : (refinedNormalFrame C σ T j l aₗ hₗ).hom.app ⊤ w =
      (1 : Γ(Spec T, ⊤)) := by
    have hv := refinedNormalFrame_coordinate_sectionTop C σ T j l aₗ hₗ
      W inf_le_right hTop sₗ
    have hsₗ : chartSections
        (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
        l inf_le_right sₗ = (1 : Γ(C.X, W)) :=
      LinearEquiv.apply_symm_apply (chartSections g l inf_le_right) 1
    rw [hsₗ, map_one] at hv
    simpa only [w, α] using hv
  have hk : (refinedNormalFrame C σ T j k aₖ hₖ).hom.app ⊤ w =
      (W.topIso.inv ≫ b.appTop) (g.transition k l) := by
    have hv := refinedNormalFrame_coordinate_sectionTop C σ T j k aₖ hₖ
      W inf_le_left hTop sₗ
    have hcoord : chartSections
        (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
        k inf_le_left sₗ = g.transition k l :=
      chartSections_other_generator (conormalCover C) g k l
    rw [hcoord] at hv
    have hs := factoredPullback_appLE_top_of_eq
      (j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) W b hb hTop
    rw [hs] at hv
    simpa only [w, α] using hv
  exact lineFrame_coordinate_of_generator
    (refinedNormalFrame C σ T j k aₖ hₖ)
    (refinedNormalFrame C σ T j l aₗ hₗ) w _ hk hl s

include hb in
/-- In affine scalar coordinates the coefficient is literally the ring map
`Γ(C.X,W) → Γ(Spec T,⊤) → T` applied to the original normal transition. -/
theorem refinedNormalFrame_transition_affine
    (s : Γ((complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticNormalDeterminant C)).restrict j, ⊤)) :
    (Scheme.ΓSpecIso T).hom ((refinedNormalFrame C σ T j k aₖ hₖ).hom.app ⊤ s) =
      ((conormalCover C k ⊓ conormalCover C l).topIso.inv ≫ b.appTop ≫
        (Scheme.ΓSpecIso T).hom)
        ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition k l) *
      (Scheme.ΓSpecIso T).hom ((refinedNormalFrame C σ T j l aₗ hₗ).hom.app ⊤ s) := by
  have h := congrArg (Scheme.ΓSpecIso T).hom
    (refinedNormalFrame_transition C σ T j k l aₖ aₗ hₖ hₗ b hb s)
  simpa only [map_mul, ConcreteCategory.comp_apply] using h

end ArithCoh.Archimedean
