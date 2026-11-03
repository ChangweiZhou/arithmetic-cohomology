module

public import RequestProject.RelativeCanonical.OriginalArithmeticConormalDeterminantLines
public import RequestProject.RelativeCanonical.ProjectiveCanonicalLineCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore

@[expose] public section

/-! Actual ambient canonical pullback and arithmetic adjunction candidate.
Intrinsic canonical-line identification and embedding independence remain separate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
namespace ArithCoh.Mumford.OriginalConormal
variable {K : Type} [Field K] [NumberField K]

/-- The actual ambient canonical pullback used by adjunction. -/
def arithmeticAmbientCanonical (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  (Scheme.Modules.pullback C.embedding).obj (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension)

theorem arithmeticAmbientCanonical_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (arithmeticAmbientCanonical C) :=
  pullback_locallyRankOne _ _ (pnTwist_locallyRankOne (𝓞 K) C.dimension (-((C.dimension : ℤ)+1)))

/-- The global actual adjunction candidate. Its intrinsic comparison is still required. -/
def omegaAdj (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  sheafTensor (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C)

theorem omegaAdj_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyRankOne (omegaAdj C) :=
  sheafTensor_locallyRankOne _ _ (arithmeticNormalDeterminant_locallyRankOne C)
    (arithmeticAmbientCanonical_locallyRankOne C)

end ArithCoh.Mumford.OriginalConormal
