import RequestProject.Faltings.Calculus.ForwardVerticalAffineLocalizedKernel

/-!
# Faltings 1984 forward §2 — source-specific narrow verification driver

Only a CHECK DRIVER. This file has not been run under pinned
Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Run a single focused file within 280 seconds; do not trigger the root
multi-thousand-task build or Actions under the exhausted minute budget.
These checks do not imply Faltings RR, Noether or a metric isometry.
-/

#check ArithCoh.Faltings.Calculus.originalSurjectiveAffine_localizedKernel
#check ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_surjective
#check ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_localizedKernel

#print axioms ArithCoh.Faltings.Calculus.originalSurjectiveAffine_localizedKernel
#print axioms ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_surjective
#print axioms ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_localizedKernel
