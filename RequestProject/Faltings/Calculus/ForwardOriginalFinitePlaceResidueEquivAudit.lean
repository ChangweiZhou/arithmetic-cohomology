import RequestProject.Faltings.Calculus.ForwardOriginalFinitePlaceResidueEquiv

/-!
# Faltings 1984 forward §2 — source-specific narrow verification driver

Only a CHECK DRIVER. This file has not been run under pinned
Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Run a single focused file within 280 seconds; do not trigger the root
multi-thousand-task build or Actions under the exhausted minute budget.
These checks do not imply Faltings RR, Noether or a metric isometry.
-/

#check ArithCoh.Faltings.Calculus.originalFinitePrime_quotResidueEquiv
#check ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueEquiv
#check ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueFinite
#check ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueCard

#print axioms ArithCoh.Faltings.Calculus.originalFinitePrime_quotResidueEquiv
#print axioms ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueEquiv
#print axioms ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueFinite
#print axioms ArithCoh.Faltings.Calculus.originalFinitePrime_schemeResidueCard
