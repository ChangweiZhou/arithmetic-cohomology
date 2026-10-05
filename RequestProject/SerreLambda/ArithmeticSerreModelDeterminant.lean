module

public import RequestProject.SerreLambda.ArithmeticSerreDeterminant
public import RequestProject.SerreLambda.IntegralModelMapFamily

/-! Transport of the actual chosen-model Serre line map to arbitrary finite
projective models of the same two geometric Čech truncations. The comparison
maps here are the original S4 maps, with their genuine homotopy coherence.
This file does not assert a change-of-cover or line-sheaf naturality square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The geometric Serre map on arbitrary integral determinant coordinates of
arbitrary finite projective models over the fixed geometric Čech complexes.
Only projective model comparisons are chosen; the middle map is the proved
geometric trace/inverse assembly. -/
def arithmeticSerreLambdaOnModels
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  exact integralModelMapFamily P Q
    (integralDeterminantData (𝓞 K) K P.P0) (integralDeterminantData (𝓞 K) K P.P1)
    (integralDeterminantData (𝓞 K) K Q.P0) (integralDeterminantData (𝓞 K) K Q.P1)
    (SERRE_lambda_chosen C L hL) M N p0 p1 q0 q1

/-- Changing the source finite projective model, including its determinant
coordinates, commutes with the actual transported Serre line map. -/
theorem arithmeticSerreLambdaOnModels_source
    (M M' : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (p0' : IntegralDeterminantData (𝓞 K) K M'.P0)
    (p1' : IntegralDeterminantData (𝓞 K) K M'.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (modelDeterminantComparison M M' p0 p1 p0' p1').trans
      (arithmeticSerreLambdaOnModels C L hL M' N p0' p1' q0 q1) =
        arithmeticSerreLambdaOnModels C L hL M N p0 p1 q0 q1 := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact integralModelMapFamily_source P Q b0 b1 c0 c1
    (SERRE_lambda_chosen C L hL) M M' N p0 p1 p0' p1' q0 q1

/-- Changing the target finite projective model also commutes as an equality
of actual integral line maps. -/
theorem arithmeticSerreLambdaOnModels_target
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C.toProjectiveFlatRelativeCurve L))
    (N N' : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
    (q0' : IntegralDeterminantData (𝓞 K) K N'.P0)
    (q1' : IntegralDeterminantData (𝓞 K) K N'.P1) :
    (arithmeticSerreLambdaOnModels C L hL M N p0 p1 q0 q1).trans
      (modelDeterminantComparison N N' q0 q1 q0' q1') =
        arithmeticSerreLambdaOnModels C L hL M N' p0 p1 q0' q1' := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact integralModelMapFamily_target P Q b0 b1 c0 c1
    (SERRE_lambda_chosen C L hL) M N N' p0 p1 q0 q1 q0' q1'

end ArithCoh.SerreLambda
