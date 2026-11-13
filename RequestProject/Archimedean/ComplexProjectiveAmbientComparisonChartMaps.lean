import RequestProject.Archimedean.ComplexProjectiveAmbientComparisonOverlaps

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Exact chart-map section and open identities

SOURCE-ONLY: not compiled. This slice identifies the inverse image of every
actual canonical standard chart under each constructed local comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- An explicit normal form for the local comparison into projective space. -/
theorem complexProjectiveAmbientChartComparison_hom_ι
    (i : Fin (C.dimension + 1)) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
        (standardOpen ℂ C.dimension i).ι =
      (complexProjectiveAmbientChart_isAffine C σ i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom) ≫
        (standardOpen_isAffine ℂ C.dimension i).fromSpec := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  simp only [complexProjectiveAmbientChartComparisonIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, IsAffineOpen.fromSpec, Category.assoc]
  rfl

/-- Global sections of the constructed local isomorphism are the normalized
section-ring map, via the actual restriction-scheme top identifications. -/
theorem complexProjectiveAmbientChartComparison_appTop
    (i : Fin (C.dimension + 1)) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    (standardOpen ℂ C.dimension i).topIso.inv ≫
        (complexProjectiveAmbientChartComparisonIso C σ i).hom.appTop ≫
        (complexProjectiveAmbientChartOpen C σ i).topIso.hom =
      CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  simp only [complexProjectiveAmbientChartComparisonIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Scheme.Hom.comp_appTop,
    IsAffineOpen.isoSpec_hom_appTop, IsAffineOpen.isoSpec_inv_appTop, Category.assoc]
  change (standardOpen ℂ C.dimension i).topIso.inv ≫
      (standardOpen ℂ C.dimension i).topIso.hom ≫
      (Scheme.ΓSpecIso Γ(space ℂ C.dimension, standardOpen ℂ C.dimension i)).inv ≫
      (Spec.map (CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i)).hom ≫
      (complexProjectiveAmbientChartOpen C σ i).topIso.inv ≫
      (complexProjectiveAmbientChartOpen C σ i).topIso.hom = _
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- The local chart comparison has the actual overlap preimage. Both sides
are the nonvanishing locus of the same normalized coordinate ratio. -/
theorem complexProjectiveAmbientChartComparison_preimage
    (i j : Fin (C.dimension + 1)) :
    ((complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
        (standardOpen ℂ C.dimension i).ι) ⁻¹ᵁ standardOpen ℂ C.dimension j =
      (complexProjectiveAmbientChartOpen C σ i).ι ⁻¹ᵁ
        complexProjectiveAmbientChartOpen C σ j := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  let q := (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
    (standardOpen ℂ C.dimension i).ι
  have hq : q ⁻¹ᵁ standardOpen ℂ C.dimension i = ⊤ := by
    simp only [q, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
      Scheme.Hom.preimage_top]
  change q ⁻¹ᵁ standardOpen ℂ C.dimension j = _
  calc
    q ⁻¹ᵁ standardOpen ℂ C.dimension j =
        q ⁻¹ᵁ (standardOpen ℂ C.dimension i ⊓ standardOpen ℂ C.dimension j) := by
      rw [Scheme.Hom.preimage_inf, hq, top_inf_eq]
    _ = q ⁻¹ᵁ (space ℂ C.dimension).basicOpen
        (coordinateSection ℂ C.dimension i j) := by
      rw [coordinateSection_basicOpen]
    _ = (complexProjectiveAmbientChartOpen C σ i).ι ⁻¹ᵁ
        (complexProjectiveAmbient C σ).basicOpen
          (complexProjectiveAmbientChartComparisonAlgEquiv C σ i
            (coordinateSection ℂ C.dimension i j)) := by
      dsimp only [q]
      rw [complexProjectiveAmbientChartComparison_hom_ι,
        Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
        IsAffineOpen.fromSpec_preimage_basicOpen, SpecMap_preimage_basicOpen]
      exact (complexProjectiveAmbientChartOpen C σ i).toSpecΓ_preimage_basicOpen _
    _ = (complexProjectiveAmbientChartOpen C σ i).ι ⁻¹ᵁ
        complexProjectiveAmbientChartOpen C σ j := by
      rw [complexProjectiveAmbientChartComparisonAlgEquiv_coordinate]
      change (complexProjectiveAmbientChartOpen C σ i).ι ⁻¹ᵁ
        (complexProjectiveAmbient C σ).basicOpen
          (complexProjectiveAmbientCoordinateSection C σ i j) = _
      rw [complexProjectiveAmbientCoordinateSection_basicOpen,
        Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]

end ArithCoh.Archimedean
