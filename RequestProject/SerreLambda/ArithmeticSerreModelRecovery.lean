module

public import RequestProject.SerreLambda.ArithmeticSerreModelDeterminant

/-! The identity-model regression for the actual transported Serre family.
The generic composition lemma keeps the large middle geometric map opaque. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The transported family recovers exactly the original chosen-model map. -/
theorem arithmeticSerreLambdaOnModels_chosen :
    arithmeticSerreLambdaOnModels C L hL
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
      (arithmeticSerreTargetFiniteModel C L hL)
      (integralDeterminantData (𝓞 K) K
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
      (integralDeterminantData (𝓞 K) K
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P0)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P1) =
        SERRE_lambda_chosen C L hL := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact integralModelMapFamily_chosen P Q b0 b1 c0 c1 (SERRE_lambda_chosen C L hL)

end ArithCoh.SerreLambda
