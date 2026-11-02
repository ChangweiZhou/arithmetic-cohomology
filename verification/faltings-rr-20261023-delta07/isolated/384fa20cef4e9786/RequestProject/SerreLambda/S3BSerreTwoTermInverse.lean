import RequestProject.SerreLambda.S3BSerreTwoTermComparison
import RequestProject.Curves.PerfectModel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual reversed-dual-to-geometric-model Serre map, obtained by lifting
the identity through the already proved trace quasi-isomorphism. -/

noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

theorem arithmeticS3BSerreTwoTermInverse_exists :
    ∃ u : TwoTermHom
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)
      (arithmeticSerreTargetFiniteModel C L hL).d,
      Nonempty (TwoTermHomotopy
        ((arithmeticS3BSerreTwoTermComparison C L hL).comp u)
        (TwoTermHom.id _)) :=
  exists_lift_of_quasiIso (TwoTermHom.id _)
    (arithmeticS3BSerreTwoTermComparison C L hL)
    (arithmeticS3BSerreTwoTermComparison_isQuasiIso C L hL)

/-- The finite-projective Serre map in the direction required by the S6 exit. -/
def arithmeticS3BSerreTwoTermInverse :
    TwoTermHom
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)
      (arithmeticSerreTargetFiniteModel C L hL).d :=
  (arithmeticS3BSerreTwoTermInverse_exists C L hL).choose

def arithmeticS3BSerreTwoTermInverse_homotopy :
    TwoTermHomotopy
      ((arithmeticS3BSerreTwoTermComparison C L hL).comp
        (arithmeticS3BSerreTwoTermInverse C L hL)) (TwoTermHom.id _) :=
  (arithmeticS3BSerreTwoTermInverse_exists C L hL).choose_spec.some

theorem arithmeticS3BSerreTwoTermInverse_isQuasiIso :
    IsQuasiIso (arithmeticS3BSerreTwoTermInverse C L hL) :=
  isQuasiIso_of_comp_homotopy (isQuasiIso_id _)
    (arithmeticS3BSerreTwoTermComparison_isQuasiIso C L hL)
    (arithmeticS3BSerreTwoTermInverse C L hL)
    (arithmeticS3BSerreTwoTermInverse_homotopy C L hL)

/-- Every inverse compatible with the original trace map yields the same
homotopy class, so the projective lift is not an additional normalization. -/
theorem arithmeticS3BSerreTwoTermInverse_independent
    (u : TwoTermHom
      (DRR.dualD (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).d)
      (arithmeticSerreTargetFiniteModel C L hL).d)
    (H : TwoTermHomotopy ((arithmeticS3BSerreTwoTermComparison C L hL).comp u)
      (TwoTermHom.id _)) :
    Nonempty (TwoTermHomotopy u (arithmeticS3BSerreTwoTermInverse C L hL)) :=
  homotopy_of_comp_homotopy
    (arithmeticS3BSerreTwoTermComparison_isQuasiIso C L hL) u
    (arithmeticS3BSerreTwoTermInverse C L hL)
    (H.trans (arithmeticS3BSerreTwoTermInverse_homotopy C L hL).symm)

end ArithCoh.SerreLambda

#print ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse
#print axioms ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse
#print ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse_isQuasiIso
#print axioms ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse_isQuasiIso
#print ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse_independent
#print axioms ArithCoh.SerreLambda.arithmeticS3BSerreTwoTermInverse_independent
