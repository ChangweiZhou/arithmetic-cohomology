import RequestProject.Archimedean.ComplexProjectiveAmbientChart

/-! The two projections of the actual ambient tensor chart, recorded before
passing to its coordinate-ring equivalence. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

@[reassoc] theorem complexProjectiveAmbientChartTensorIso_hom_left
    (i : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    (complexProjectiveAmbientChartTensorIso C σ i).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := 𝓞 K) (A := ℂ) (B := Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
          ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)))) =
      (complexProjectiveAmbientChartOpen C σ i).ι ≫
        pullback.snd (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
          (complexArithmeticBaseMap K σ) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  simp only [complexProjectiveAmbientChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_fst, IsPullback.isoPullback_hom_fst]

@[reassoc] theorem complexProjectiveAmbientChartTensorIso_hom_right
    (i : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
    (complexProjectiveAmbientChartTensorIso C σ i).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := 𝓞 K) (A := ℂ) (B := Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
          ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i))).toRingHom) =
      (complexProjectiveAmbientProjection C σ ∣_
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) ≫
        (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i).isoSpec.hom := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  change (complexProjectiveAmbientChartTensorIso C σ i).hom ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight :
          Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
            ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i) →ₐ[𝓞 K]
          ℂ ⊗[𝓞 K] Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
            ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)))) = _
  simp only [complexProjectiveAmbientChartTensorIso, Iso.trans_hom, Category.assoc,
    pullbackSpecIso_hom_snd, IsPullback.isoPullback_hom_snd]

end ArithCoh.Archimedean
