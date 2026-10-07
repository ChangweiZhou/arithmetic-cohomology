module

public import RequestProject.SerreLambda.ArithmeticSerreGeometricInverseNaturality
public import RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant
public import RequestProject.SerreLambda.IntegralSerreDeterminantNaturality

/-! Naturality of the actual integral Serre line map under an isomorphism
of the original line sheaves on the fixed curve and embedding. All geometric
roof/trace comparisons and both actual finite-model maps are constructed
from the supplied original morphism. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (e : L ≅ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
  (M' : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L'))
  (N : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
  (N' : FiniteProjectiveModel (𝓞 K)
    (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L' hL')))
  (p0 : IntegralDeterminantData (𝓞 K) K M.P0) (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (p0' : IntegralDeterminantData (𝓞 K) K M'.P0) (p1' : IntegralDeterminantData (𝓞 K) K M'.P1)
  (q0 : IntegralDeterminantData (𝓞 K) K N.P0) (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
  (q0' : IntegralDeterminantData (𝓞 K) K N'.P0) (q1' : IntegralDeterminantData (𝓞 K) K N'.P1)

/-- The independently recomputed geometric Serre determinant commutes with
actual determinant transport of the original source and target isomorphisms. -/
theorem arithmeticSerreLambdaGeometricOnModels_naturality :
    ((modelDeterminantAlong M M' p0 p1 p0' p1'
      (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
      (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)).trans
        (arithmeticSerreLambdaGeometricOnModels C L' hL' M' N' p0' p1' q0' q1')).trans
      (modelDeterminantAlong N' N q0' q1' q0 q1
        (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTargetMap C hL hL' e.hom))
        (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTargetIso C hL hL' e))) =
    arithmeticSerreLambdaGeometricOnModels C L hL M N p0 p1 q0 q1 := by
  exact integralSerreDeterminant_naturality p0 p1 p0' p1' q0 q1 q0' q1'
    (commonCechSourceModelMap C.toProjectiveFlatRelativeCurve e.hom M M')
    (arithmeticSerreTargetModelMap C L L' hL hL' e.hom N N')
    (arithmeticSerreGeometricModelInverse C L hL M N)
    (arithmeticSerreGeometricModelInverse C L' hL' M' N')
    (modelComparisonAlong_isQuasiIso M M' _
      (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e))
    (modelComparisonAlong_isQuasiIso N' N _
      (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTargetIso C hL hL' e)))
    (arithmeticSerreGeometricModelInverse_isQuasiIso C L hL M N)
    (arithmeticSerreGeometricModelInverse_isQuasiIso C L' hL' M' N')
    (arithmeticSerreGeometricModelInverse_naturality C L L' hL hL' e.hom M M' N N').some

/-- The canonical finite-model-and-basis family has the same actual
line-sheaf naturality square, by the proved independent geometric identification. -/
theorem arithmeticSerreLambdaOnModels_naturality :
    ((modelDeterminantAlong M M' p0 p1 p0' p1'
      (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
      (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)).trans
        (arithmeticSerreLambdaOnModels C L' hL' M' N' p0' p1' q0' q1')).trans
      (modelDeterminantAlong N' N q0' q1' q0 q1
        (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTargetMap C hL hL' e.hom))
        (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTargetIso C hL hL' e))) =
    arithmeticSerreLambdaOnModels C L hL M N p0 p1 q0 q1 := by
  let a := modelDeterminantAlong M M' p0 p1 p0' p1'
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)
  let b := modelDeterminantAlong N' N q0' q1' q0 q1
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTargetMap C hL hL' e.hom))
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTargetIso C hL hL' e))
  have ht := arithmeticSerreLambdaGeometricOnModels_eq C L' hL' M' N' p0' p1' q0' q1'
  have hs := arithmeticSerreLambdaGeometricOnModels_eq C L hL M N p0 p1 q0 q1
  have H := arithmeticSerreLambdaGeometricOnModels_naturality C L L' hL hL' e M M' N N'
    p0 p1 p0' p1' q0 q1 q0' q1'
  exact (congrArg
    (fun s : LambdaLine p0'.lattice p1'.lattice ≃ₗ[𝓞 K] LambdaLine q0'.lattice q1'.lattice =>
      (a.trans s).trans b) ht).symm.trans (H.trans hs)

end ArithCoh.SerreLambda
