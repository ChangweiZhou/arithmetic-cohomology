import RequestProject.Archimedean.ComplexProjectiveAmbientComparisonCompatibility
import Mathlib.AlgebraicGeometry.Gluing

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The actual complex projective ambient isomorphism over the actual complex base

SOURCE-ONLY: not compiled. The forward map glues the proved normalized chart
maps. The inverse chart maps glue because they factor through an actual source
chart on each overlap, where the forward map is a monomorphism. Both inverse
identities and the scalar square are checked on the actual covers.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective

namespace ArithCoh.Archimedean

private theorem ambientComparison_cancel_on_open {X Y T : Scheme}
    (q : X ⟶ Y) (U : X.Opens) [Mono (U.ι ≫ q)] (a b : T ⟶ X)
    (ha : ⊤ ≤ a ⁻¹ᵁ U) (hb : ⊤ ≤ b ⁻¹ᵁ U) (h : a ≫ q = b ≫ q) : a = b := by
  have hr : a.resLE U ⊤ ha = b.resLE U ⊤ hb := by
    apply (cancel_mono (U.ι ≫ q)).1
    simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι_assoc] using
      congrArg (fun f => (⊤ : T.Opens).ι ≫ f) h
  apply (cancel_epi T.topIso.hom).1
  change (⊤ : T.Opens).ι ≫ a = (⊤ : T.Opens).ι ≫ b
  rw [← Scheme.Hom.resLE_comp_ι a ha, ← Scheme.Hom.resLE_comp_ι b hb, hr]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The forward morphism is glued from the actual normalized chart maps. -/
def complexProjectiveAmbientComparisonHom :
    complexProjectiveAmbient C σ ⟶ space ℂ C.dimension :=
  (complexProjectiveAmbientComparisonCover C σ).glueMorphisms
    (fun i => (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
      (standardOpen ℂ C.dimension i).ι)
    (fun i j => complexProjectiveAmbientChartComparison_compatibility C σ i j)

/-- The glued forward map restricts to the constructed chart comparison. -/
theorem complexProjectiveAmbientComparisonHom_chart (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbientChartOpen C σ i).ι ≫
        complexProjectiveAmbientComparisonHom C σ =
      (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
        (standardOpen ℂ C.dimension i).ι :=
  Scheme.Cover.ι_glueMorphisms (complexProjectiveAmbientComparisonCover C σ) _ _ i

/-- Every local inverse is a section of the glued forward map on its actual
canonical chart. -/
theorem complexProjectiveAmbientComparison_inv_chart_hom (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
        (complexProjectiveAmbientChartOpen C σ i).ι ≫
        complexProjectiveAmbientComparisonHom C σ =
      (standardOpen ℂ C.dimension i).ι := by
  rw [complexProjectiveAmbientComparisonHom_chart]
  simp only [Iso.inv_hom_id_assoc]

/-- Inverse chart maps have the actual reverse overlap preimage, derived from
the proved forward open identity and the local inverse identity. -/
theorem complexProjectiveAmbientChartComparison_inv_preimage
    (i j : Fin (C.dimension + 1)) :
    ((complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
        (complexProjectiveAmbientChartOpen C σ i).ι) ⁻¹ᵁ
        complexProjectiveAmbientChartOpen C σ j =
      (standardOpen ℂ C.dimension i).ι ⁻¹ᵁ standardOpen ℂ C.dimension j := by
  have h := congrArg (fun U => (complexProjectiveAmbientChartComparisonIso C σ i).inv ⁻¹ᵁ U)
    (complexProjectiveAmbientChartComparison_preimage C σ i j)
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id_assoc] using h.symm

/-- The inverse chart maps agree on the actual intersection of their canonical
charts. Their common image lies in the first ambient chart, where the glued
forward map is the already constructed chart isomorphism followed by inclusion. -/
theorem complexProjectiveAmbientChartComparison_inv_compatibility_inf
    (i j : Fin (C.dimension + 1)) :
    (space ℂ C.dimension).homOfLE
        (show standardOpen ℂ C.dimension i ⊓ standardOpen ℂ C.dimension j ≤
          standardOpen ℂ C.dimension i from inf_le_left) ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
      (complexProjectiveAmbientChartOpen C σ i).ι =
    (space ℂ C.dimension).homOfLE
        (show standardOpen ℂ C.dimension i ⊓ standardOpen ℂ C.dimension j ≤
          standardOpen ℂ C.dimension j from inf_le_right) ≫
      (complexProjectiveAmbientChartComparisonIso C σ j).inv ≫
      (complexProjectiveAmbientChartOpen C σ j).ι := by
  let W := standardOpen ℂ C.dimension i ⊓ standardOpen ℂ C.dimension j
  have hi : W ≤ standardOpen ℂ C.dimension i := inf_le_left
  have hj : W ≤ standardOpen ℂ C.dimension j := inf_le_right
  let a := ((space ℂ C.dimension).homOfLE hi ≫
    (complexProjectiveAmbientChartComparisonIso C σ i).inv) ≫
    (complexProjectiveAmbientChartOpen C σ i).ι
  let b := ((space ℂ C.dimension).homOfLE hj ≫
    (complexProjectiveAmbientChartComparisonIso C σ j).inv) ≫
    (complexProjectiveAmbientChartOpen C σ j).ι
  have ha : ⊤ ≤ a ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ i := by
    simp only [a, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top, le_refl]
  have hb : ⊤ ≤ b ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ i := by
    dsimp only [b]
    rw [Category.assoc, Scheme.Hom.comp_preimage,
      complexProjectiveAmbientChartComparison_inv_preimage,
      ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    intro x hx
    exact x.property.1
  have hab : a ≫ complexProjectiveAmbientComparisonHom C σ =
      b ≫ complexProjectiveAmbientComparisonHom C σ := by
    dsimp only [a, b]
    simp only [Category.assoc, complexProjectiveAmbientComparison_inv_chart_hom,
      Scheme.homOfLE_ι]
  haveI : Mono ((complexProjectiveAmbientChartOpen C σ i).ι ≫
      complexProjectiveAmbientComparisonHom C σ) := by
    rw [complexProjectiveAmbientComparisonHom_chart]
    infer_instance
  have heq := ambientComparison_cancel_on_open
    (complexProjectiveAmbientComparisonHom C σ)
    (complexProjectiveAmbientChartOpen C σ i) a b ha hb hab
  simpa only [a, b, Category.assoc] using heq

/-- The inverse compatibility in the literal pullback form used by gluing. -/
theorem complexProjectiveAmbientChartComparison_inv_compatibility
    (i j : Fin (C.dimension + 1)) :
    pullback.fst (standardOpen ℂ C.dimension i).ι (standardOpen ℂ C.dimension j).ι ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
      (complexProjectiveAmbientChartOpen C σ i).ι =
    pullback.snd (standardOpen ℂ C.dimension i).ι (standardOpen ℂ C.dimension j).ι ≫
      (complexProjectiveAmbientChartComparisonIso C σ j).inv ≫
      (complexProjectiveAmbientChartOpen C σ j).ι := by
  apply (cancel_epi (isPullback_opens_inf
    (standardOpen ℂ C.dimension i) (standardOpen ℂ C.dimension j)).isoPullback.hom).1
  simpa only [IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc] using
      complexProjectiveAmbientChartComparison_inv_compatibility_inf C σ i j

/-- The inverse morphism is glued from the actual inverse chart isomorphisms. -/
def complexProjectiveAmbientComparisonInv :
    space ℂ C.dimension ⟶ complexProjectiveAmbient C σ :=
  (standardCover ℂ C.dimension).glueMorphisms
    (fun i => (complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
      (complexProjectiveAmbientChartOpen C σ i).ι)
    (fun i j => complexProjectiveAmbientChartComparison_inv_compatibility C σ i j)

/-- The glued inverse has the prescribed actual chart restriction. -/
theorem complexProjectiveAmbientComparisonInv_chart (i : Fin (C.dimension + 1)) :
    (standardOpen ℂ C.dimension i).ι ≫ complexProjectiveAmbientComparisonInv C σ =
      (complexProjectiveAmbientChartComparisonIso C σ i).inv ≫
        (complexProjectiveAmbientChartOpen C σ i).ι :=
  Scheme.Cover.ι_glueMorphisms (standardCover ℂ C.dimension) _ _ i

/-- The two glued maps are inverse on the actual ambient cover. -/
theorem complexProjectiveAmbientComparison_hom_inv :
    complexProjectiveAmbientComparisonHom C σ ≫ complexProjectiveAmbientComparisonInv C σ =
      𝟙 (complexProjectiveAmbient C σ) := by
  apply (complexProjectiveAmbientComparisonCover C σ).hom_ext
  intro i
  change (complexProjectiveAmbientChartOpen C σ i).ι ≫
    (complexProjectiveAmbientComparisonHom C σ ≫ complexProjectiveAmbientComparisonInv C σ) =
    (complexProjectiveAmbientChartOpen C σ i).ι ≫ 𝟙 _
  rw [← Category.assoc, complexProjectiveAmbientComparisonHom_chart]
  simp only [Category.assoc, complexProjectiveAmbientComparisonInv_chart,
    Iso.hom_inv_id_assoc, Category.comp_id]

/-- The two glued maps are inverse on the actual canonical projective cover. -/
theorem complexProjectiveAmbientComparison_inv_hom :
    complexProjectiveAmbientComparisonInv C σ ≫ complexProjectiveAmbientComparisonHom C σ =
      𝟙 (space ℂ C.dimension) := by
  apply (standardCover ℂ C.dimension).hom_ext
  intro i
  change (standardOpen ℂ C.dimension i).ι ≫
    (complexProjectiveAmbientComparisonInv C σ ≫ complexProjectiveAmbientComparisonHom C σ) =
    (standardOpen ℂ C.dimension i).ι ≫ 𝟙 _
  rw [← Category.assoc, complexProjectiveAmbientComparisonInv_chart]
  simp only [Category.assoc, complexProjectiveAmbientComparisonHom_chart,
    Iso.inv_hom_id_assoc, Category.comp_id]

/-- The actual arithmetic projective ambient after complex base change is the
canonical projective space of the same dimension over the complex numbers. -/
def complexProjectiveAmbientComparisonIso :
    complexProjectiveAmbient C σ ≅ space ℂ C.dimension where
  hom := complexProjectiveAmbientComparisonHom C σ
  inv := complexProjectiveAmbientComparisonInv C σ
  hom_inv_id := complexProjectiveAmbientComparison_hom_inv C σ
  inv_hom_id := complexProjectiveAmbientComparison_inv_hom C σ

/-- The global comparison preserves the literal pullback second projection. -/
theorem complexProjectiveAmbientComparisonIso_over :
    (complexProjectiveAmbientComparisonIso C σ).hom ≫ structureMap ℂ C.dimension =
      pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ) := by
  apply (complexProjectiveAmbientComparisonCover C σ).hom_ext
  intro i
  change (complexProjectiveAmbientChartOpen C σ i).ι ≫
    (complexProjectiveAmbientComparisonHom C σ ≫ structureMap ℂ C.dimension) = _
  rw [← Category.assoc, complexProjectiveAmbientComparisonHom_chart]
  simpa only [Category.assoc] using complexProjectiveAmbientChartComparison_over C σ i

/-- The actual complex fibre embeds into canonical complex projective space. -/
def complexFibreCanonicalProjectiveEmbedding : complexFibre C σ ⟶ space ℂ C.dimension :=
  complexFibreProjectiveEmbedding C σ ≫ (complexProjectiveAmbientComparisonIso C σ).hom

/-- Closed immersion follows from the existing cartesian arithmetic embedding
and the constructed ambient isomorphism. -/
theorem complexFibreCanonicalProjectiveEmbedding_isClosedImmersion :
    IsClosedImmersion (complexFibreCanonicalProjectiveEmbedding C σ) := by
  letI := complexFibreProjectiveEmbedding_isClosedImmersion C σ
  change IsClosedImmersion (complexFibreProjectiveEmbedding C σ ≫
    (complexProjectiveAmbientComparisonIso C σ).hom)
  infer_instance

/-- The resulting closed embedding is over the existing complex-fibre map. -/
theorem complexFibreCanonicalProjectiveEmbedding_over :
    complexFibreCanonicalProjectiveEmbedding C σ ≫ structureMap ℂ C.dimension =
      complexFibreMap C σ := by
  rw [complexFibreCanonicalProjectiveEmbedding, Category.assoc,
    complexProjectiveAmbientComparisonIso_over, complexFibreProjectiveEmbedding_base]

end ArithCoh.Archimedean
