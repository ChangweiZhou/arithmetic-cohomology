import RequestProject.Faltings.Calculus.Theorem1OriginalGreenResidueCovariance
import RequestProject.Faltings.Calculus.Theorem1OriginalGreenFrameInsertion

/-!
Focused source gate for original fixed-fibre Green reciprocity and
canonical-chart diagonal regular part, specialized to the previously
proved repeated-point insertion scalar recurrence.

Do NOT mistake this for a check of the actual DRR algebraic
determinant map's isometry or theta descent. It has not run yet.
Only compile after the pinned Lean/Mathlib toolchain is available:

  timeout 280s lake env lean RequestProject/Verification/FaltingsTheorem1OriginalGreenInsertionAudit.lean
-/

#print axioms ArithCoh.Faltings.Calculus.originalIndexedGreenFactor_symm
#print axioms ArithCoh.Faltings.Calculus.originalIndexedGreenFactor_pos
#print axioms ArithCoh.Faltings.Calculus.originalGreenResidue_ratio_limit
#print axioms ArithCoh.Faltings.Calculus.originalGreenDivisorNormScale_insert
#print axioms ArithCoh.Faltings.Calculus.originalGreen_fr_detInsertion_isometry

#print axioms ArithCoh.Faltings.Calculus.originalGreenResidue_actualChart_change
