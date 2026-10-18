import RequestProject.Faltings.Calculus.Theorem1ThetaCurvatureAlgebra

/-!
Focused proof gate for the FINITE-SUM curvature cancellation appearing
in Faltings's Theorem 1 on printed p.397.

This does NOT audit the still-missing geometric Green ddbar-to-theta
form identity or the canonical determinant-insertion isometry.

Under the pinned Mathlib and Lean toolchain run:
  timeout 280s lake env lean RequestProject/Verification/FaltingsTheorem1ThetaCurvatureAudit.lean

Do not mark a proof checked until compilation succeeds and the
reported axioms contain no sorryAx or new geometry axiom.
-/

#print axioms ArithCoh.Faltings.Calculus.greenTheta_pairDifference_doubleSum
#print axioms ArithCoh.Faltings.Calculus.greenTheta_diagonal_coefficient
#print axioms ArithCoh.Faltings.Calculus.theorem1_theta_curvature_algebra
