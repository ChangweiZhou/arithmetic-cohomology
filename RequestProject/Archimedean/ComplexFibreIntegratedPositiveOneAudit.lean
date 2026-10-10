import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneEigenbasis
import RequestProject.Archimedean.ConstructedSpectralMetricCandidate

/-!
# Focused DRR positive-one verification gate

This file intentionally uses ordinary `import`, not the Lean `module`
syntax, because the checked endpoint dependency reports use
`#print axioms`. All imported producers and the pinned Mathlib
closure must compile before any line below can be executed.

No complete arithmetic DRR or Quillen theorem is claimed by these checks.
-/

open ArithCoh.Archimedean

#check @complexFibreIntegratedNonfixedDbarBasis_span_closure
#check @complexFibreIntegratedDbarBasis_inner
#check @complexFibreIntegratedNormalizedOneVector_orthonormal
#check @complexFibreIntegratedNormalizedOneVector_span_closure
#check @complexFibreIntegratedPositiveOneRangeHilbertBasis
#check @complexFibreIntegratedPositiveOneRangeHilbertBasis_actualEigenEquation
#check @constructedSpectralMetricScale_logDet

#print axioms complexFibreIntegratedNonfixedDbarBasis_span_closure
#print axioms complexFibreIntegratedDbarBasis_inner
#print axioms complexFibreIntegratedNormalizedOneVector_span_closure
#print axioms complexFibreIntegratedPositiveOneRangeHilbertBasis
#print axioms complexFibreIntegratedPositiveOneRangeHilbertBasis_actualEigenEquation
#print axioms constructedSpectralMetricScale_logDet
