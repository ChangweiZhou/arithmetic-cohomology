import RequestProject.Archimedean.ComplexFibreProjectiveEmbedding
import RequestProject.Archimedean.AffineBaseChangeChartTensor
import RequestProject.Archimedean.ProjectivePolynomialScalarExtension

/-! Genuine polynomial spectrum charts on the actual base-changed projective
ambient scheme. The isomorphisms are produced from the original projective
charts and their cartesian base change, rather than supplied as chart data. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

def complexProjectiveAmbientChartOpen (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbient C σ).Opens :=
  complexProjectiveAmbientProjection C σ ⁻¹ᵁ
    ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i

def complexProjectiveAmbientChartTensorIso (i : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    (complexProjectiveAmbientChartOpen C σ i).toScheme ≅
      Spec (CommRingCat.of (ℂ ⊗[𝓞 K]
        Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
          ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i))) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  let U := ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i
  let hU := ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i
  let f := ArithCoh.Projective.structureMap (𝓞 K) C.dimension
  have h₀ : IsPullback (complexProjectiveAmbientProjection C σ ∣_ U)
      ((complexProjectiveAmbientChartOpen C σ i).ι ≫ pullback.snd f
        (complexArithmeticBaseMap K σ))
      (U.ι ≫ f) (complexArithmeticBaseMap K σ) :=
    (isPullback_morphismRestrict (complexProjectiveAmbientProjection C σ) U).paste_vert
      (IsPullback.of_hasPullback f (complexArithmeticBaseMap K σ))
  have h : IsPullback
      ((complexProjectiveAmbientChartOpen C σ i).ι ≫ pullback.snd f
        (complexArithmeticBaseMap K σ))
      ((complexProjectiveAmbientProjection C σ ∣_ U) ≫ hU.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) ℂ)))
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K)
        Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U)))) := by
    refine h₀.flip.of_iso (Iso.refl _) (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using
        complexArithmeticBaseMap_eq_spec K σ
    · change (U.ι ≫ f) ≫ 𝟙 _ = hU.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K)
          Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U)))
      rw [sectionsAlgebra_spec f U hU]
      simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
        Category.comp_id]
  exact h.isoPullback ≪≫ pullbackSpecIso (𝓞 K) ℂ
    Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U)

def complexProjectiveAmbientChartPolynomialIso (i : Fin (C.dimension + 1)) :
    (complexProjectiveAmbientChartOpen C σ i).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial
        {j : Fin (C.dimension + 1) // j ≠ i} ℂ)) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  exact complexProjectiveAmbientChartTensorIso C σ i ≪≫
    Scheme.Spec.mapIso
      (ArithCoh.Projective.projectiveChartScalarExtensionEquiv
        (𝓞 K) ℂ C.dimension i).toRingEquiv.toCommRingCatIso.symm.op

theorem complexProjectiveAmbientChart_isAffine (i : Fin (C.dimension + 1)) :
    IsAffineOpen (complexProjectiveAmbientChartOpen C σ i) :=
  IsAffine.of_isIso (complexProjectiveAmbientChartPolynomialIso C σ i).hom

theorem complexProjectiveAmbientChart_curve_preimage (i : Fin (C.dimension + 1)) :
    complexFibreProjectiveEmbedding C σ ⁻¹ᵁ complexProjectiveAmbientChartOpen C σ i =
      complexFibreCurveChartOpen C σ i :=
  complexFibreProjectiveEmbedding_chart C σ i

end ArithCoh.Archimedean
