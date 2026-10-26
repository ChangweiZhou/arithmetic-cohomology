import RequestProject.Archimedean.ComplexProjectiveAmbientSections

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Actual complex projective ambient: normalized affine chart comparison

SOURCE-ONLY: this file has not been compiled or exposed to any import overlay.
The existing scalar actions and projective coordinates are preserved literally.
This file does not assert that the chart maps glue globally.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The complement-indexed polynomial comparison, preserving the actual
structural complex scalars on the base-changed ambient chart. -/
def complexProjectiveAmbientComplementPolynomialAlgEquiv
    (i : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    MvPolynomial {j : Fin (C.dimension + 1) // j ≠ i} ℂ ≃ₐ[ℂ]
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  exact (projectiveChartScalarExtensionEquiv (𝓞 K) ℂ C.dimension i).symm.trans
    (complexProjectiveAmbientChartSectionAlgEquiv C σ i)

/-- Every polynomial variable is the literal arithmetic coordinate pullback. -/
theorem complexProjectiveAmbientComplementPolynomialAlgEquiv_X
    (i : Fin (C.dimension + 1))
    (j : {j : Fin (C.dimension + 1) // j ≠ i}) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    complexProjectiveAmbientComplementPolynomialAlgEquiv C σ i (MvPolynomial.X j) =
      (complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i)
        (coordinateSection (𝓞 K) C.dimension i j.val) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  have h := congrArg (projectiveChartScalarExtensionEquiv
      (𝓞 K) ℂ C.dimension i).symm
    (projectiveChartScalarExtensionEquiv_coordinate (𝓞 K) ℂ C.dimension i j)
  simp only [AlgEquiv.symm_apply_apply] at h
  simp only [complexProjectiveAmbientComplementPolynomialAlgEquiv, AlgEquiv.trans_apply]
  rw [← h]
  exact complexProjectiveAmbientChartSectionRingEquiv_includeRight C σ i _

/-- The actual complex projective chart section algebra maps to the actual
base-changed chart section algebra, with no transported scalar action. -/
def complexProjectiveAmbientChartComparisonAlgEquiv
    (i : Fin (C.dimension + 1)) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    Γ(space ℂ C.dimension, standardOpen ℂ C.dimension i) ≃ₐ[ℂ]
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  exact (projectiveOriginalScalarPolynomialAlgEquiv ℂ C.dimension i).symm.trans
    (complexProjectiveAmbientComplementPolynomialAlgEquiv C σ i)

/-- Coordinate normalization includes the diagonal ratio, rather than adding
an assumption that the numerator coordinate is distinct or nonvanishing. -/
theorem complexProjectiveAmbientChartComparisonAlgEquiv_coordinate
    (i j : Fin (C.dimension + 1)) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    complexProjectiveAmbientChartComparisonAlgEquiv C σ i
        (coordinateSection ℂ C.dimension i j) =
      (complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i)
        (coordinateSection (𝓞 K) C.dimension i j) := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  by_cases hji : j = i
  · subst j
    have hC := coordinateSection_self ℂ C.dimension i le_rfl
    have hR := coordinateSection_self (𝓞 K) C.dimension i le_rfl
    rw [resO_refl] at hC hR
    rw [hC, hR, map_one, map_one]
  · rw [← projectiveOriginalScalarPolynomialAlgEquiv_X ℂ C.dimension i ⟨j, hji⟩]
    simp only [complexProjectiveAmbientChartComparisonAlgEquiv, AlgEquiv.trans_apply,
      AlgEquiv.symm_apply_apply]
    exact complexProjectiveAmbientComplementPolynomialAlgEquiv_X C σ i ⟨j, hji⟩

/-- The chart isomorphism is constructed contravariantly from the normalized
section algebra equivalence, not supplied as geometric input. -/
def complexProjectiveAmbientChartComparisonIso (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbientChartOpen C σ i).toScheme ≅
      (standardOpen ℂ C.dimension i).toScheme := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  exact (complexProjectiveAmbientChart_isAffine C σ i).isoSpec ≪≫
    Scheme.Spec.mapIso
      (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingEquiv.toCommRingCatIso.op ≪≫
    (standardOpen_isAffine ℂ C.dimension i).isoSpec.symm

/-- Literal scalar-map compatibility for the actual two structure maps. -/
theorem complexProjectiveAmbientChartComparison_scalar (i : Fin (C.dimension + 1)) :
    letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    affineSectionScalarMap (structureMap ℂ C.dimension) (standardOpen ℂ C.dimension i) ≫
      CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom =
      affineSectionScalarMap
        (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
        (complexProjectiveAmbientChartOpen C σ i) := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  ext c
  exact (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).commutes c

/-- Each local comparison is over the existing complex base. -/
theorem complexProjectiveAmbientChartComparison_over (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbientChartComparisonIso C σ i).hom ≫
        (standardOpen ℂ C.dimension i).ι ≫ structureMap ℂ C.dimension =
      (complexProjectiveAmbientChartOpen C σ i).ι ≫
        pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ) := by
  letI := (structureMap ℂ C.dimension).sectionsAlgebra (standardOpen ℂ C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  let hU := complexProjectiveAmbientChart_isAffine C σ i
  let hV := standardOpen_isAffine ℂ C.dimension i
  simp only [complexProjectiveAmbientChartComparisonIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  change hU.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom) ≫
      hV.isoSpec.inv ≫ (standardOpen ℂ C.dimension i).ι ≫ structureMap ℂ C.dimension = _
  change hU.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom
        (complexProjectiveAmbientChartComparisonAlgEquiv C σ i).toRingHom) ≫
      hV.fromSpec ≫ structureMap ℂ C.dimension = _
  rw [← spec_affineSectionScalarMap (structureMap ℂ C.dimension)
    (standardOpen ℂ C.dimension i) hV]
  rw [← Spec.map_comp, complexProjectiveAmbientChartComparison_scalar]
  rw [spec_affineSectionScalarMap _ _ hU]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]

end ArithCoh.Archimedean
