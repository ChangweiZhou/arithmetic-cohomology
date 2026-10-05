module

public import RequestProject.SerreLambda.CommonTwistSerreRoofNaturality

/-! The two concrete geometric target-model lifts into the common roof are
homotopic over its original translated Čech projection. This is actual
K-projective uniqueness, after the target-map square has been proved. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL hL'
variable
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
  (N' : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L' hL')))

/-- The actual lift of the independent target map commutes with both genuine
geometric roofs up to chain homotopy. The original source map may be noninvertible. -/
theorem arithmeticCommonTwistSerreLift_naturality :
    Nonempty (Homotopy
      (HomologicalComplex.extendMap (twoTermCochainMap
          (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
        (ComplexShape.embeddingUpIntGE (C.codimension : ℤ)) ≫
        arithmeticSerreGeometricModelLift C L hL N ≫
        serreCechTotalMap (𝓞 K) C.dimension
          (arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f))
      (arithmeticSerreGeometricModelLift C L' hL' N' ≫
        serreCechTotalMap (𝓞 K) C.dimension
          (arithmeticCommonTwistSerreTruncationRight C L L' hL hL' f))) := by
  let g := HomologicalComplex.extendMap (twoTermCochainMap
    (arithmeticSerreTargetModelMap C L L' hL hL' f N N'))
    (ComplexShape.embeddingUpIntGE (C.codimension : ℤ))
  letI := serreTranslatedFiniteModel_isKProjective N' (C.codimension : ℤ)
  apply serreKProjectiveLift_homotopy
    (arithmeticCommonTwistSerreRoofRight C L L' hL hL' f)
    (arithmeticCommonTwistSerreRoofRight_quasiIso C L L' hL hL' f)
    (arithmeticSerreModelToTranslatedCech C L' hL' N' ≫
      arithmeticSerreTranslatedTargetMap C L L' hL hL' f)
  · have H := ((arithmeticSerreGeometricModelLift_homotopy C L hL N).compLeft g).trans
      (arithmeticSerreTargetModelMap_homotopy C L L' hL hL' f N N')
    simpa only [Category.assoc, arithmeticCommonTwistSerreRoofRight_left,
      arithmeticSerreGeometricRoofRight] using H
  · have H := (arithmeticSerreGeometricModelLift_homotopy C L' hL' N').compRight
      (arithmeticSerreTranslatedTargetMap C L L' hL hL' f)
    simpa only [Category.assoc, arithmeticCommonTwistSerreRoofRight_right,
      arithmeticSerreGeometricRoofRight] using H

end Presented
end ArithCoh.SerreLambda
