import RequestProject.Faltings.Calculus.Theorem1CanonicalBergmanEvaluation

/-!
Exact focused proof gate for the ORIGINAL omegaAdj H0 Bergman producer.

Only the genuine complex-fibre H0 evaluation, existing integrated L2
inner product, Riesz dual equivalence, and Parseval are imported.

This checks both the frame-independent canonical differential density
and the minimum-norm interpolation for the actual point evaluation.
The file is a TEST TARGET, not a passed compiler receipt.
No theorem about actual det RΓ insertion is claimed.

With the repo-pinned Lean 4.28 and Mathlib cache:
  timeout 280s lake env lean RequestProject/Verification/FaltingsTheorem1BergmanEvaluationAudit.lean

The only acceptable logical axioms are Lean's standard
propext, Classical.choice, Quot.sound; check the output for sorryAx.
-/

#print axioms ArithCoh.Archimedean.complexFibreOmegaH0EvalRiesz_inner
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0Eval_parseval
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0DiagonalDensity_basis_independent
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0DiagonalDensity_eq_evalNorm
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0DiagonalDensity_pos_of_eval_ne_zero
#print axioms ArithCoh.Archimedean.rieszLeastNormLift_evaluation
#print axioms ArithCoh.Archimedean.rieszLeastNormLift_norm
#print axioms ArithCoh.Archimedean.rieszLeastNormLift_minimal
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0LeastNormLift_minimal
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0LeastNormLift_norm

#print axioms ArithCoh.Archimedean.complexFibreOmegaH0BergmanKernel_eq_riesz
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0BergmanKernel_basis_independent
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0BergmanKernel_hermitian
#print axioms ArithCoh.Archimedean.complexFibreOmegaH0BergmanKernel_diagonal
