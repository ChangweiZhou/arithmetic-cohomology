import RequestProject.Archimedean.ComplexProjectiveAmbientComparisonMapExt

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Forward compatibility of the actual normalized ambient chart comparisons

SOURCE-ONLY: not compiled. The equality is proved from the coordinate product
law and polynomial-chart extensionality; it is not a gluing hypothesis.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The local comparison on a subopen pulls back sections by the normalized
chart ring map followed by the actual ambient restriction map. -/
theorem complexProjectiveAmbientChartComparison_restrict_appLE
    (i : Fin (C.dimension + 1)) {W : (complexProjectiveAmbient C σ).Opens}
    (hW : W ≤ complexProjectiveAmbientChartOpen C σ i)
    (hq : ⊤ ≤ (((complexProjectiveAmbient C σ).homOfLE hW ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
      (standardOpen ℂ C.dimension i).ι) ⁻¹ᵁ standardOpen ℂ C.dimension i) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    (((complexProjectiveAmbient C σ).homOfLE hW ≫
        (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
        (standardOpen ℂ C.dimension i).ι).appLE
          (standardOpen ℂ C.dimension i) ⊤ hq ≫ W.topIso.hom =
      CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom ≫
      (complexProjectiveAmbient C σ).presheaf.map (homOfLE hW).op := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  rw [ambientComparison_factor_appLE, Scheme.Hom.comp_appTop]
  rw [← complexProjectiveAmbientChartComparison_appTop C σ i,
    ← ambientComparison_homOfLE_topIso hW]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Literal coordinate normalization persists on every actual subopen. -/
theorem complexProjectiveAmbientChartComparison_restrict_coordinate
    (i k : Fin (C.dimension + 1)) {W : (complexProjectiveAmbient C σ).Opens}
    (hW : W ≤ complexProjectiveAmbientChartOpen C σ i)
    (hq : ⊤ ≤ (((complexProjectiveAmbient C σ).homOfLE hW ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
      (standardOpen ℂ C.dimension i).ι) ⁻¹ᵁ standardOpen ℂ C.dimension i) :
    W.topIso.hom
      ((((complexProjectiveAmbient C σ).homOfLE hW ≫
        (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
        (standardOpen ℂ C.dimension i).ι).appLE
          (standardOpen ℂ C.dimension i) ⊤ hq (coordinateSection ℂ C.dimension i k)) =
      resO hW (complexProjectiveAmbientCoordinateSection C σ i k) := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  have h := congrArg (fun a => a.hom (coordinateSection ℂ C.dimension i k))
    (complexProjectiveAmbientChartComparison_restrict_appLE C σ i hW hq)
  change W.topIso.hom
      ((((complexProjectiveAmbient C σ).homOfLE hW ≫
        (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
        (standardOpen ℂ C.dimension i).ι).appLE
          (standardOpen ℂ C.dimension i) ⊤ hq (coordinateSection ℂ C.dimension i k)) =
    resO hW (complexProjectiveAmbientChartComparisonAlgEquiv C σ i
      (coordinateSection ℂ C.dimension i k)) at h
  simpa only [complexProjectiveAmbientChartComparisonAlgEquiv_coordinate,
    complexProjectiveAmbientCoordinateSection] using h

/-- On the actual intersection of two ambient charts, the forward local maps
agree. The cancelled factor is proved to be a unit by the genuine reverse
coordinate ratio. No domain or nonzero-divisor assumption is used. -/
theorem complexProjectiveAmbientChartComparison_compatibility_inf
    (i j : Fin (C.dimension + 1)) :
    (complexProjectiveAmbient C σ).homOfLE
        (show complexProjectiveAmbientChartOpen C σ i ⊓
          complexProjectiveAmbientChartOpen C σ j ≤ complexProjectiveAmbientChartOpen C σ i
          from inf_le_left) ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
      (standardOpen ℂ C.dimension i).ι =
    (complexProjectiveAmbient C σ).homOfLE
        (show complexProjectiveAmbientChartOpen C σ i ⊓
          complexProjectiveAmbientChartOpen C σ j ≤ complexProjectiveAmbientChartOpen C σ j
          from inf_le_right) ≫
      (complexProjectiveAmbientChartComparisonIso C σ j).hom ≫
      (standardOpen ℂ C.dimension j).ι := by
  let W := complexProjectiveAmbientChartOpen C σ i ⊓ complexProjectiveAmbientChartOpen C σ j
  have hi : W ≤ complexProjectiveAmbientChartOpen C σ i := inf_le_left
  have hj : W ≤ complexProjectiveAmbientChartOpen C σ j := inf_le_right
  let f := ((complexProjectiveAmbient C σ).homOfLE hi ≫
    (complexProjectiveAmbientChartComparisonIso C σ i).hom) ≫
    (standardOpen ℂ C.dimension i).ι
  let g := ((complexProjectiveAmbient C σ).homOfLE hj ≫
    (complexProjectiveAmbientChartComparisonIso C σ j).hom) ≫
    (standardOpen ℂ C.dimension j).ι
  have hfi : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ C.dimension i := by
    simp only [f, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top, le_refl]
  have hgj : ⊤ ≤ g ⁻¹ᵁ standardOpen ℂ C.dimension j := by
    simp only [g, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top, le_refl]
  have hfj : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ C.dimension j := by
    dsimp only [f]
    rw [Category.assoc, Scheme.Hom.comp_preimage,
      complexProjectiveAmbientChartComparison_preimage,
      ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    intro x hx
    exact x.property.2
  have hbase : f ≫ structureMap ℂ C.dimension = g ≫ structureMap ℂ C.dimension := by
    dsimp only [f, g]
    simp only [Category.assoc, complexProjectiveAmbientChartComparison_over,
      Scheme.homOfLE_ι_assoc]
  have heq : f = g := by
    apply ambientComparison_projective_hom_ext C.dimension f g j hfj hgj hbase
    intro k
    apply W.topIso.commRingCatIsoToRingEquiv.injective
    change W.topIso.hom
        (f.appLE (standardOpen ℂ C.dimension j) ⊤ hfj
          (coordinateSection ℂ C.dimension j k.val)) =
      W.topIso.hom (g.appLE (standardOpen ℂ C.dimension j) ⊤ hgj
        (coordinateSection ℂ C.dimension j k.val))
    have hfn (l : Fin (C.dimension + 1)) :
        W.topIso.hom (f.appLE (standardOpen ℂ C.dimension i) ⊤ hfi
          (coordinateSection ℂ C.dimension i l)) =
        resO hi (complexProjectiveAmbientCoordinateSection C σ i l) :=
      complexProjectiveAmbientChartComparison_restrict_coordinate C σ i l hi hfi
    have hgn (l : Fin (C.dimension + 1)) :
        W.topIso.hom (g.appLE (standardOpen ℂ C.dimension j) ⊤ hgj
          (coordinateSection ℂ C.dimension j l)) =
        resO hj (complexProjectiveAmbientCoordinateSection C σ j l) :=
      complexProjectiveAmbientChartComparison_restrict_coordinate C σ j l hj hgj
    have hp := congrArg W.topIso.hom
      (ambientComparison_projective_pullback_comp C.dimension f i j k.val hfi hfj)
    simp only [map_mul] at hp
    rw [hfn j, hfn k.val] at hp
    rw [hgn k.val]
    have hunit : IsUnit (resO hi (complexProjectiveAmbientCoordinateSection C σ i j)) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨resO hj (complexProjectiveAmbientCoordinateSection C σ j i), ?_⟩
      simpa only [complexProjectiveAmbientCoordinateSection_self, map_one] using
        (complexProjectiveAmbientCoordinateSection_comp_of_le C σ i j i hi hj)
    apply hunit.mul_left_cancel
    exact hp.trans
      (complexProjectiveAmbientCoordinateSection_comp_of_le C σ i j k.val hi hj).symm
  simpa only [f, g, Category.assoc] using heq

/-- The exact pullback-form compatibility consumed by `Cover.glueMorphisms`. -/
theorem complexProjectiveAmbientChartComparison_compatibility
    (i j : Fin (C.dimension + 1)) :
    pullback.fst (complexProjectiveAmbientChartOpen C σ i).ι
        (complexProjectiveAmbientChartOpen C σ j).ι ≫
      (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
      (standardOpen ℂ C.dimension i).ι =
    pullback.snd (complexProjectiveAmbientChartOpen C σ i).ι
        (complexProjectiveAmbientChartOpen C σ j).ι ≫
      (complexProjectiveAmbientChartComparisonIso C σ j).hom ≫
      (standardOpen ℂ C.dimension j).ι := by
  apply (cancel_epi (isPullback_opens_inf
    (complexProjectiveAmbientChartOpen C σ i)
    (complexProjectiveAmbientChartOpen C σ j)).isoPullback.hom).1
  simpa only [IsPullback.isoPullback_hom_fst_assoc,
    IsPullback.isoPullback_hom_snd_assoc] using
      complexProjectiveAmbientChartComparison_compatibility_inf C σ i j

end ArithCoh.Archimedean
