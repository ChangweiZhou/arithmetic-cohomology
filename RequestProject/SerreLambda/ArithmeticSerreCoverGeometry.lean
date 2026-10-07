module

public import RequestProject.SerreLambda.ArithmeticSerreCoverDeterminant
public import RequestProject.SerreLambda.CurveCoverGeometricModels
public import RequestProject.SerreLambda.ArithmeticSerreGeometricModelDeterminant

/-! Recompute the original geometric Serre trace for finite models on arbitrary
actual affine covers, after constructing their genuine common-Čech realizations.
The finite terms and differentials are retained. The resulting inverse is
identified up to actual homotopy, and its determinant equals the coherent
cover family. No trace-comparison square is supplied as an input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda
-- Preserve the actual trace inverse and integral maps as opaque primitives
-- while comparing their two assembly wrappers.
attribute [local irreducible] arithmeticSerreGeometricModelInverse
  integralDualDeterminant twoTermDetTransport SERRE_lambda_chosen
  curveCoverModelDeterminant modelDeterminantComparison
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
local instance arithmeticSerreCoverGeometry_isSeparated : C.X.IsSeparated :=
  arithmeticCurve_isSeparated C.toProjectiveFlatRelativeCurve
local instance arithmeticSerreCoverGeometry_compactSpace : CompactSpace C.X :=
  arithmeticCurve_compactSpace C.toProjectiveFlatRelativeCurve
variable {𝔘 𝔙 : FiniteAffineCover C.X}
  (M : FiniteProjectiveModel (𝓞 K) (cechComplexR (baseHom C.f) L 𝔘))
  (N : FiniteProjectiveModel (𝓞 K)
    (cechComplexR (baseHom C.f) (arithmeticSerreTarget C L hL) 𝔙))

/-- An inverse in the required direction, obtained from independently lifted
original geometric trace on the two cover models, retaining their finite d. -/
def arithmeticSerreGeometricInverseOnCovers : TwoTermHom (DRR.dualD M.d) N.d :=
  arithmeticSerreGeometricModelInverse C L hL
    (coverToCommonCechModel C.toProjectiveFlatRelativeCurve L hL M)
    (coverToCommonCechModel C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) N)

theorem arithmeticSerreGeometricInverseOnCovers_isQuasiIso :
    IsQuasiIso (arithmeticSerreGeometricInverseOnCovers C L hL M N) :=
  arithmeticSerreGeometricModelInverse_isQuasiIso C L hL _ _

/-- The chosen geometric inverse transported by genuine original cover maps. -/
def arithmeticSerreTransportedInverseOnCovers : TwoTermHom (DRR.dualD M.d) N.d :=
  (arithmeticCoverModelComparison C (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL)
    (arithmeticSerreTargetAnchorModel C L hL) N).comp
      ((arithmeticS3BSerreTwoTermInverse C L hL).comp
        (dualHom (arithmeticCoverModelComparison C L hL
          (arithmeticSerreSourceAnchorModel C L hL) M)))

/-- Recomputed and transported actual inverse maps agree up to the original
two-component chain homotopy, before any determinant or Picard quotient. -/
theorem arithmeticSerreGeometricInverseOnCovers_comparison :
    Nonempty (TwoTermHomotopy (arithmeticSerreGeometricInverseOnCovers C L hL M N)
      (arithmeticSerreTransportedInverseOnCovers C L hL M N)) := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  letI : (arithmeticSerreTarget C L hL).IsQuasicoherent :=
    locallyRankOne_isQuasicoherent _ (arithmeticSerreTarget_locallyRankOne C L hL)
  let A := coverToCommonCechModel C.toProjectiveFlatRelativeCurve L hL M
  let B := coverToCommonCechModel C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL) N
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  obtain ⟨H⟩ := arithmeticSerreGeometricModelInverse_comparison C L hL A B
  obtain ⟨HS⟩ := coverToCommonCechModel_targetComparison
    C.toProjectiveFlatRelativeCurve L hL M P
  obtain ⟨HT⟩ := coverToCommonCechModel_targetComparison
    C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL) N Q
  let HD := dualHomotopy HS
  refine ⟨H.trans ?_⟩
  exact (HT.compRight (e := (arithmeticS3BSerreTwoTermInverse C L hL).comp
      (dualHom (projectiveModel_comparison P A)))).trans
    (HD.compLeft (e :=
      (arithmeticCoverModelComparison C (arithmeticSerreTarget C L hL)
        (arithmeticSerreTarget_locallyRankOne C L hL)
        (arithmeticSerreTargetAnchorModel C L hL) N).comp
          (arithmeticS3BSerreTwoTermInverse C L hL)))

/-- Direct determinant assembly of the independently recomputed geometric
inverse on the given cover models. -/
def arithmeticSerreLambdaGeometricOnCovers
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice :=
  (integralDualDeterminant p0 p1 M.d).trans
    (twoTermDetTransport p1.dual p0.dual q0 q1
      (arithmeticSerreGeometricInverseOnCovers C L hL M N)
      (arithmeticSerreGeometricInverseOnCovers_isQuasiIso C L hL M N))

set_option maxHeartbeats 800000 in
/-- The actual geometric determinant on arbitrary covers is the coherent
cover/model/coordinate family. This equality transfers its proved coherence. -/
theorem arithmeticSerreLambdaGeometricOnCovers_eq
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    arithmeticSerreLambdaGeometricOnCovers C L hL M N p0 p1 q0 q1 =
      arithmeticSerreLambdaOnCovers C L hL M N p0 p1 q0 q1 := by
  letI : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  letI : (arithmeticSerreTarget C L hL).IsQuasicoherent :=
    locallyRankOne_isQuasicoherent _ (arithmeticSerreTarget_locallyRankOne C L hL)
  let A := coverToCommonCechModel C.toProjectiveFlatRelativeCurve L hL M
  let B := coverToCommonCechModel C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL) N
  change arithmeticSerreLambdaGeometricOnModels C L hL A B p0 p1 q0 q1 = _
  rw [arithmeticSerreLambdaGeometricOnModels_eq]
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let b0 := integralDeterminantData (𝓞 K) K P.P0
  let b1 := integralDeterminantData (𝓞 K) K P.P1
  let c0 := integralDeterminantData (𝓞 K) K Q.P0
  let c1 := integralDeterminantData (𝓞 K) K Q.P1
  have hs := coverToCommonCechModel_sourceDeterminant
    C.toProjectiveFlatRelativeCurve L hL M p0 p1 P b0 b1
  have ht := coverToCommonCechModel_targetDeterminant
    C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
    (arithmeticSerreTarget_locallyRankOne C L hL) N q0 q1 Q c0 c1
  exact (congrArg₂
    (fun (a : LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K] LambdaLine b0.lattice b1.lattice)
      (b : LambdaLine c0.lattice c1.lattice ≃ₗ[𝓞 K] LambdaLine q0.lattice q1.lattice) =>
        (a.trans (SERRE_lambda_chosen C L hL)).trans b) hs ht).symm

end ArithCoh.SerreLambda
