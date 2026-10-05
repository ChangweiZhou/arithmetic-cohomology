module

public import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
public import RequestProject.SerreLambda.CommonCechSourceModelHomotopy
public import RequestProject.SerreLambda.ArithmeticSerreModelGeometry

/-! The two actual finite-model maps used by line-sheaf naturality: the
covariant lift of the original source map and the contravariant lift of the
independent tensor/inverse-line target map. Both retain original Čech maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
  (f : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
  (N' : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L' hL')))

/-- The original independent contravariant target map on translated full Čech complexes. -/
def arithmeticSerreTranslatedTargetMap :
    arithmeticSerreTranslatedCech C L' hL' ⟶ arithmeticSerreTranslatedCech C L hL :=
  HomologicalComplex.extendMap
    ((serreSheafCechFunctor (𝓞 K) C.dimension).map
      ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))

/-- The actual target finite-model map, lifted from that original geometric target map. -/
def arithmeticSerreTargetModelMap : TwoTermHom N'.d N.d :=
  commonCechSourceModelMap C.toProjectiveFlatRelativeCurve (arithmeticSerreTargetMap C hL hL' f) N' N

/-- Its augmentation triangle is the actual translated source-map homotopy. -/
def arithmeticSerreTargetModelMap_homotopy :
    Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap
          (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫
        arithmeticSerreModelToTranslatedCech C L hL N)
      (arithmeticSerreModelToTranslatedCech C L' hL' N' ≫
        arithmeticSerreTranslatedTargetMap C L L' hL hL' f) :=
  commonCechSourceModelMapTranslated_homotopy C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTargetMap C hL hL' f) N' N (C.codimension : ℤ)

/-- An original line-sheaf isomorphism gives an actual source-model
quasi-isomorphism, including bijectivity of the full cokernel. -/
theorem arithmeticSerreSourceModelMap_isQuasiIso (e : L ≅ L') :
    IsQuasiIso (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve e.hom M M') :=
  modelComparisonAlong_isQuasiIso M M'
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)

/-- The independently constructed target isomorphism gives the genuine
contravariant target-model quasi-isomorphism. -/
theorem arithmeticSerreTargetModelMap_isQuasiIso (e : L ≅ L') :
    IsQuasiIso (arithmeticSerreTargetModelMap C L L' hL hL' e.hom N N') :=
  modelComparisonAlong_isQuasiIso N' N
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve (arithmeticSerreTargetMap C hL hL' e.hom))
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTargetIso C hL hL' e))

end ArithCoh.SerreLambda
