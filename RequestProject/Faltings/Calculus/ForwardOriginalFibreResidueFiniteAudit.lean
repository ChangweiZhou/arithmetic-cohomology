import RequestProject.Faltings.Calculus.ForwardOriginalFibreResidueFinite

/-!
# Faltings 1984 forward §2 — source-specific narrow verification driver

Only a CHECK DRIVER. This file has not been run under pinned
Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Run a single focused file within 280 seconds; do not trigger the root
multi-thousand-task build or Actions under the exhausted minute budget.
These checks do not imply Faltings RR, Noether or a metric isometry.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecRing_isArtinian
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpec_localFinite
#check ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_stalk_finite
#check ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_residueFinite
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_surfaceResidueFinite
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_finiteContribution_of_onlyFibreKernel

#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecRing_isArtinian
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpec_localFinite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_stalk_finite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVerticalMeeting_residueFinite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_surfaceResidueFinite
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
