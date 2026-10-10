import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneGram

/-!
# Minimal prefix audit: original dbar span and exact Gram matrix

The updated Gram statement uses the intrinsic inner product (rather than
an `if i=j` requiring classical decidable equality in the declaration).
This eliminates the precisely identified pinned-Lean CI elaboration failure.

Compile the first two new producer modules without importing the much
larger continuation. CI rerun follows the three concrete elaboration repairs in
PositiveOneSpan (partial-map congruence and range-beta reductions).

Compile without importing the much
larger degree-one heat/Zeta/GAGA closure. A successful focused build
establishes only these endpoints, not the full positive/full degree-one
Hilbert basis or arithmetic DRR.
-/

open ArithCoh.Archimedean

#check @complexFibreIntegratedResolventBasis_mem_dbarDomain
#check @complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar
#check @complexFibreIntegratedNonfixedDbarBasis_span_closure
#check @complexFibreIntegratedDbarBasis_inner
#check @complexFibreIntegratedNonfixedDbarBasis_inner_zero

#print axioms complexFibreIntegratedNonfixedBasis_derivative_eq_smul_dbar
#print axioms complexFibreIntegratedNonfixedDbarBasis_span_closure
#print axioms complexFibreIntegratedDbarBasis_inner
#print axioms complexFibreIntegratedNonfixedDbarBasis_inner_zero
