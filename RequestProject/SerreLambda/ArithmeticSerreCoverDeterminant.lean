module

public import RequestProject.SerreLambda.ArithmeticSerreDeterminant
public import RequestProject.SerreLambda.CurveCechAnchorComparison
public import RequestProject.SerreLambda.CurveCoverModelComparison
public import RequestProject.SerreLambda.LinearEquivSandwichCoherence

/-! The chosen geometric Serre determinant, realized on genuine arbitrary
finite affine covers. Each comparison is induced by actual section restrictions
on a common refinement. Its cover/model/coordinate coherence is proved below.
Identification with an independently recomputed trace is a separate geometric
comparison theorem; the transported family alone does not supply that theorem. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
  ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget integralDeterminantData

local instance : C.X.IsSeparated := arithmeticCurve_isSeparated C.toProjectiveFlatRelativeCurve
local instance : CompactSpace C.X := arithmeticCurve_compactSpace C.toProjectiveFlatRelativeCurve


/-- The genuine common-refinement comparison, with quasicoherence derived
from the supplied line frames inside the definition. -/
def arithmeticCoverModelComparison
    {𝔘 𝔙 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔙)) :
    TwoTermHom M.d N.d := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelComparison L (baseHom C.f) M N

theorem arithmeticCoverModelComparison_isQuasiIso
    {𝔘 𝔙 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔙)) :
    IsQuasiIso (arithmeticCoverModelComparison C L hL M N) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelComparison_isQuasiIso L (baseHom C.f) M N

/-- The actual integral determinant of that same common-cover comparison.
The public type depends only on the original line frames, not an extra QC premise. -/
def arithmeticCoverModelDeterminant
    {𝔘 𝔙 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔙))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant L (baseHom C.f) M N p0 p1 q0 q1

theorem arithmeticCoverModelDeterminant_comp
    {𝔘 𝔙 𝔗 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔙))
    (T : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔗))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
    (s0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (s1 : IntegralDeterminantData (𝓞 K) K T.P1) :
    (arithmeticCoverModelDeterminant C L hL M N p0 p1 q0 q1).trans
      (arithmeticCoverModelDeterminant C L hL N T q0 q1 s0 s1) =
        arithmeticCoverModelDeterminant C L hL M T p0 p1 s0 s1 := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant_comp L (baseHom C.f) M N T p0 p1 q0 q1 s0 s1

theorem arithmeticCoverModelDeterminant_id
    {𝔘 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    arithmeticCoverModelDeterminant C L hL M M p0 p1 p0 p1 = LinearEquiv.refl (𝓞 K) _ := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  exact curveCoverModelDeterminant_id L (baseHom C.f) M p0 p1

/-- The original source finite complex, now with its literal ordered-section
realization on the preimage standard cover. -/
def arithmeticSerreSourceAnchorModel :=
  curveAnchorOrderedModel C.toProjectiveFlatRelativeCurve L
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)

/-- The original target finite complex with the same geometric realization. -/
def arithmeticSerreTargetAnchorModel :=
  curveAnchorOrderedModel C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
    (arithmeticSerreTargetFiniteModel C L hL)

attribute [local irreducible] SERRE_lambda_chosen arithmeticCoverModelDeterminant

/-- Actual integral Serre transport on arbitrary source and target covers.
The finite terms and their full differentials are those provided by the models. -/
def arithmeticSerreLambdaOnCovers
    {𝔘 𝔙 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (arithmeticSerreTarget C L hL) 𝔙))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice :=
  ((arithmeticCoverModelDeterminant C L hL M
    (arithmeticSerreSourceAnchorModel C L hL) p0 p1
    (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P0)
    (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P1)).trans
    (SERRE_lambda_chosen C L hL)).trans
      (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL)
        (arithmeticSerreTargetAnchorModel C L hL) N
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P1)
        q0 q1)

/-- Simultaneously changing the source cover, finite model, and determinant
coordinates leaves the transported actual line map unchanged. -/
theorem arithmeticSerreLambdaOnCovers_source
    {𝔘 𝔘' 𝔙 : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (M' : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘'))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (arithmeticSerreTarget C L hL) 𝔙))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (p0' : IntegralDeterminantData (𝓞 K) K M'.P0)
    (p1' : IntegralDeterminantData (𝓞 K) K M'.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (arithmeticCoverModelDeterminant C L hL M M' p0 p1 p0' p1').trans
      (arithmeticSerreLambdaOnCovers C L hL M' N p0' p1' q0 q1) =
        arithmeticSerreLambdaOnCovers C L hL M N p0 p1 q0 q1 := by
  let P := arithmeticSerreSourceAnchorModel C L hL
  let Q := arithmeticSerreTargetAnchorModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact linearEquivSandwich_source (R := 𝓞 K)
    (A := LambdaLine p0.lattice p1.lattice) (A' := LambdaLine p0'.lattice p1'.lattice)
    (P := LambdaLine b0.lattice b1.lattice) (Q := LambdaLine c0.lattice c1.lattice)
    (B := LambdaLine q0.lattice q1.lattice)
    (arithmeticCoverModelDeterminant C L hL M M' p0 p1 p0' p1')
    (arithmeticCoverModelDeterminant C L hL M' P p0' p1' b0 b1)
    (arithmeticCoverModelDeterminant C L hL M P p0 p1 b0 b1)
    (SERRE_lambda_chosen C L hL)
    (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q N c0 c1 q0 q1)
    (arithmeticCoverModelDeterminant_comp C L hL M M' P p0 p1 p0' p1' b0 b1)

/-- The corresponding target cover/model/coordinate square commutes as an
equality of integral linear equivalences, before passage to any Picard class. -/
theorem arithmeticSerreLambdaOnCovers_target
    {𝔘 𝔙 𝔙' : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (arithmeticSerreTarget C L hL) 𝔙))
    (N' : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (arithmeticSerreTarget C L hL) 𝔙'))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1)
    (q0' : IntegralDeterminantData (𝓞 K) K N'.P0)
    (q1' : IntegralDeterminantData (𝓞 K) K N'.P1) :
    (arithmeticSerreLambdaOnCovers C L hL M N p0 p1 q0 q1).trans
      (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL)
        N N' q0 q1 q0' q1') =
      arithmeticSerreLambdaOnCovers C L hL M N' p0 p1 q0' q1' := by
  let P := arithmeticSerreSourceAnchorModel C L hL
  let Q := arithmeticSerreTargetAnchorModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact linearEquivSandwich_target (R := 𝓞 K)
    (A := LambdaLine p0.lattice p1.lattice) (P := LambdaLine b0.lattice b1.lattice)
    (Q := LambdaLine c0.lattice c1.lattice) (B := LambdaLine q0.lattice q1.lattice)
    (B' := LambdaLine q0'.lattice q1'.lattice)
    (arithmeticCoverModelDeterminant C L hL M P p0 p1 b0 b1)
    (SERRE_lambda_chosen C L hL)
    (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q N c0 c1 q0 q1)
    (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) N N' q0 q1 q0' q1')
    (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q N' c0 c1 q0' q1')
    (arithmeticCoverModelDeterminant_comp C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q N N' c0 c1 q0 q1 q0' q1')

/-- On the original geometric anchor models this is exactly the checked
chosen integral Serre map, with no scalar renormalization. -/
theorem arithmeticSerreLambdaOnCovers_anchor :
    arithmeticSerreLambdaOnCovers C L hL
      (arithmeticSerreSourceAnchorModel C L hL) (arithmeticSerreTargetAnchorModel C L hL)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P0)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P1)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P0)
      (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P1) =
      SERRE_lambda_chosen C L hL := by
  let P := arithmeticSerreSourceAnchorModel C L hL
  let Q := arithmeticSerreTargetAnchorModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  exact linearEquivSandwich_eq_of_refl (R := 𝓞 K)
    (A := LambdaLine b0.lattice b1.lattice) (B := LambdaLine c0.lattice c1.lattice)
    (SERRE_lambda_chosen C L hL)
    (arithmeticCoverModelDeterminant C L hL P P b0 b1 b0 b1)
    (arithmeticCoverModelDeterminant C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q Q c0 c1 c0 c1)
    (arithmeticCoverModelDeterminant_id C L hL P b0 b1)
    (arithmeticCoverModelDeterminant_id C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) Q c0 c1)

end ArithCoh.SerreLambda
