import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation

/-!
# Faltings 1984 forward §2 — source-specific narrow verification driver

Only a CHECK DRIVER. This file has not been run under pinned
Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Run a single focused file within 280 seconds; do not trigger the root
multi-thousand-task build or Actions under the exhausted minute budget.
These checks do not imply Faltings RR, Noether or a metric isometry.
-/

#check ArithCoh.Faltings.Calculus.originalBaseSchemeResidueRingHom
#check ArithCoh.Faltings.Calculus.originalBaseSchemeResidue_specMap
#check ArithCoh.Faltings.Calculus.originalHorizontal_actualBaseSpecMap
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreAffinePullbackIso
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecRing_finite

#print axioms ArithCoh.Faltings.Calculus.originalBaseSchemeResidueRingHom
#print axioms ArithCoh.Faltings.Calculus.originalBaseSchemeResidue_specMap
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_actualBaseSpecMap
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreAffinePullbackIso
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecRing_finite
