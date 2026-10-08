module

public import RequestProject.DRR.HorizontalIteration.Geometry
public import RequestProject.SerreLambda.ArithmeticSerreClass

/-!
# Geometric Serre duality in the horizontal determinant API

The existing geometric trace map proves Serre duality for finite projective
Čech models. Here its Picard-class consequence is transported to the actual
`Det H⁰ · (Det H¹)⁻¹` used by divisor insertion. The full `H¹`, including its
integral torsion, is retained. No Serre symmetry or determinant equality is
an assumption of the final theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K]

/-- Identify the actual finite Čech model determinant with the sheaf-cohomology determinant. -/
theorem commonCech_lambda_eq_curveLambda (C : ProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    DRR.lambdaClass K (commonCechFiniteModel C L hL).d = curveLambda C L hL := by
  haveI := curve_HR_finite C L hL 0
  haveI := curve_HR_finite C L hL 1
  haveI := Module.Finite.equiv (commonCechTruncationH0 C L).symm
  haveI := Module.Finite.equiv (commonCechTruncationH1 C L hL).symm
  have h := DRR.modelLambdaClass_eq_cohomology K (commonCechFiniteModel C L hL)
  rw [modDet_congr K (commonCechTruncationH0 C L),
    modDet_congr K (commonCechTruncationH1 C L hL)] at h
  exact h

/-- Serre symmetry supplied by the proved geometric trace, with no duality hypothesis. -/
theorem curveLambda_arithmeticSerre (C : LCIProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    curveLambda C.toProjectiveFlatRelativeCurve (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) =
      curveLambda C.toProjectiveFlatRelativeCurve L hL := by
  rw [← commonCech_lambda_eq_curveLambda, ← commonCech_lambda_eq_curveLambda]
  exact arithmeticSerre_lambdaClass C L hL

/-- The restriction norm of the actual inverse line is the inverse norm. -/
theorem curveNormLine_inverse (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (L : C.X.Modules) (hL : LocallyRankOne L) :
    curveNormLine C E (lineInverse L hL) (lineInverse_locallyRankOne L hL) =
      (curveNormLine C E L hL)⁻¹ := by
  have h := curveNormLine_congr C E (lineInverseEvaluation L hL)
    (sheafTensor_locallyRankOne _ _ hL (lineInverse_locallyRankOne L hL))
    (locallyRankOne_unit C.X)
  rw [curveNormLine_tensor, curveNormLine_unit] at h
  exact (eq_inv_iff_mul_eq_one).mpr (by rw [mul_comm]; exact h)

/-- The geometric Serre target has the expected dualizing-line norm. -/
theorem curveNormLine_arithmeticSerre (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (L : C.X.Modules) (hL : LocallyRankOne L) :
    curveNormLine C.toProjectiveFlatRelativeCurve E (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) =
      curveNormLine C.toProjectiveFlatRelativeCurve E (omegaAdj C)
        (omegaAdj_locallyRankOne C) *
      (curveNormLine C.toProjectiveFlatRelativeCurve E L hL)⁻¹ := by
  unfold arithmeticSerreTarget
  rw [curveNormLine_tensor C.toProjectiveFlatRelativeCurve E _ _
    (omegaAdj_locallyRankOne C) (lineInverse_locallyRankOne L hL), curveNormLine_inverse]

end ArithCoh.DRR.HorizontalIteration
