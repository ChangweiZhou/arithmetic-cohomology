module

public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.PNSerreDuality.S3BProjectiveComparison
public import RequestProject.RelativeCanonical.LCIAtlas

/-! The actual finite projective model and S3B resolution of i_*L map to one
literal projective-space Cech realization. The comparison commutes up to a
genuine homotopy and can therefore be dualized between K-projective models.
This is the ambient trace comparison, before geometric Ext/Serre assembly. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNSerre ArithCoh.PNCoh
  ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]

/-- The actual chosen-embedding direct image; the local-rank-one proof is kept
in the interface so its finite-presentation instance is derived from geometry. -/
def arithmeticSerrePushforward (C : ProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (_hL : LocallyRankOne L) :
    (ArithCoh.Projective.space (𝓞 K) C.dimension).Modules :=
  (Scheme.Modules.pushforward C.embedding).obj L

instance arithmeticSerrePushforward_isFinitePresentation
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L) :
    (arithmeticSerrePushforward C L hL).IsFinitePresentation :=
  arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L
    (localFrames_of_locallyRankOne L hL)

variable (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

def arithmeticCommonModelComplex : CochainComplex (ModuleCat (𝓞 K)) ℤ :=
  finiteProjectiveModelComplex (commonCechFiniteModel C L hL)

def arithmeticCommonModelToCech :
    arithmeticCommonModelComplex C L hL ⟶
      sheafCechComplexZ (baseAction (pnBase (𝓞 K) C.dimension)
        (arithmeticSerrePushforward C L hL)) (pnSys (𝓞 K) C.dimension) :=
  commonCechModelToFullZ C L (commonCechFiniteModel C L hL)

theorem arithmeticCommonModelToCech_quasiIso : QuasiIso (arithmeticCommonModelToCech C L hL) :=
  commonCechModelToFullZ_quasiIso C L hL (commonCechFiniteModel C L hL)

theorem arithmeticCommonModelComplex_isKProjective :
    (arithmeticCommonModelComplex C L hL).IsKProjective :=
  finiteProjectiveModelComplex_isKProjective (commonCechFiniteModel C L hL)

variable (hN : 0 < C.dimension)

theorem arithmeticS3BComparison_exists :
    ∃ v : arithmeticCommonModelComplex C L hL ⟶
        s3bTotalCech (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN,
      Nonempty (Homotopy
        (v ≫ s3bAugmentation (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN)
        (arithmeticCommonModelToCech C L hL)) ∧
      QuasiIso v ∧ QuasiIso (dualCxMap (N := (C.dimension : ℤ)) v) :=
  exists_finiteProjectiveModel_s3b_comparison (𝓞 K) C.dimension
    (arithmeticSerrePushforward C L hL) hN (commonCechFiniteModel C L hL)
    (arithmeticCommonModelToCech C L hL) (arithmeticCommonModelToCech_quasiIso C L hL)

/-- An actual comparison map, chosen in the homotopy class determined by the
two actual augmentations into their common Cech target. -/
def arithmeticS3BComparison :
    arithmeticCommonModelComplex C L hL ⟶
      s3bTotalCech (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN :=
  (arithmeticS3BComparison_exists C L hL hN).choose

/-- The triangle is witnessed by a genuine chain homotopy. -/
def arithmeticS3BComparison_homotopy :
    Homotopy
      (arithmeticS3BComparison C L hL hN ≫
        s3bAugmentation (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN)
      (arithmeticCommonModelToCech C L hL) :=
  (arithmeticS3BComparison_exists C L hL hN).choose_spec.1.some

theorem arithmeticS3BComparison_quasiIso : QuasiIso (arithmeticS3BComparison C L hL hN) :=
  (arithmeticS3BComparison_exists C L hL hN).choose_spec.2.1

theorem arithmeticS3BComparison_dual_quasiIso :
    QuasiIso (dualCxMap (N := (C.dimension : ℤ)) (arithmeticS3BComparison C L hL hN)) :=
  (arithmeticS3BComparison_exists C L hL hN).choose_spec.2.2

/-- The existing actual S3B trace, transported to the full shifted dual of the
finite projective model. No dualization of the Cech augmentation occurs. -/
def arithmeticS3BFiniteTrace :
    s3bDualTotalCech (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN ⟶
      dualCx (arithmeticCommonModelComplex C L hL) C.dimension :=
  s3bTotalTraceMap (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN ≫
    dualCxMap (arithmeticS3BComparison C L hL hN)

theorem arithmeticS3BFiniteTrace_quasiIso : QuasiIso (arithmeticS3BFiniteTrace C L hL hN) := by
  letI := s3bTotalTraceMap_quasiIso (𝓞 K) C.dimension (arithmeticSerrePushforward C L hL) hN
  letI := arithmeticS3BComparison_dual_quasiIso C L hL hN
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- In the actual LCI input for S6, ambient positivity follows from the supplied
codimension equation and is not an additional hypothesis. -/
theorem lciArithmeticS3BFiniteTrace_quasiIso (D : LCIProjectiveFlatRelativeCurve K)
    (M : D.X.Modules) (hM : LocallyRankOne M) :
    QuasiIso (arithmeticS3BFiniteTrace D.toProjectiveFlatRelativeCurve M hM
      (by have h := D.codimension_add_one; omega)) :=
  arithmeticS3BFiniteTrace_quasiIso _ _ _ _

end ArithCoh.SerreLambda
