# The original global line Dolbeault operator is closable

The literal smooth global dbar now has a densely defined closed realization between the actual degree-zero and all-(0,1)-form integrated Hilbert completions. Its graph is the closure of the original smooth graph in their Hilbert product. The input projection is proved injective, dense and compact. The closed operator agrees exactly with the original smooth global dbar on every original smooth section.

The degree-one finite-coordinate comparison is now constructed from the actual antilinear descent law: its multiplier includes the conjugate chart derivative. Both norm bounds are derived geometrically and the completion equivalence is explicit. Degree-one energy uses the coefficient metric H and contains no area-density factor. Recovery of the accepted localized graph adds precisely the already-proved bounded partition Leibniz error.

## Exact hypotheses

The inputs are the existing number field K, projective flat relative curve C, complex embedding sigma, smooth relative-dimension-one hypothesis, module L, an actual finite frame partition P, positive smooth area density A, and positive smooth Hermitian coefficient metric H. These actual choices and the independently defined original smooth descent spaces are retained. No closability, graph inclusion compactness, norm-equivalence or carrier-identification assumption is added.

## Verified endpoints

- complexFibreIntegratedFiniteFormEquivalence: genuine all-form completion onto its finite-coordinate carrier.
- complexFibreIntegratedGlobalGraphInput_injective and _denseRange.
- complexFibreIntegratedGlobalGraphInput_isCompactOperator.
- complexFibreIntegratedDbarOperator_graph and _isClosed.
- complexFibreIntegratedDbarOperator_denseDomain and _onSmooth.
- isClosed_range_of_compact_graph_estimate: general Hilbert theorem from a supplied compact graph estimate, ready for the geometric application.

## Genuine global closed range

The actual application of the compact graph estimate now also passed: `complexFibreIntegratedGlobalGraphDerivative_isClosed_range` proves closed range of the genuine integrated graph derivative, and `complexFibreIntegratedGlobalGraphDerivative_bound_on_orthogonal_ker` supplies its positive lower bound away from its kernel. Every estimate and compactness input is provided by the constructed original graph.

## Remaining work

The finite-kernel and concrete weak-resolvent consumers are still being checked and are not claimed in this checkpoint. Adjoint regularity, finite-dimensional degree-one cokernel, full Hodge comparison, algebraic/analytic GAGA bijectivity, Quillen normalization and full DRR remain unfinished. This construction is not a claim of choice-independent Arakelov normalization.

## Checks and branch

All seven new producer files passed ordinary focused Lean 4.28.0 checks against the existing pinned Mathlib, one process, -j1 -M6500 and 180 seconds per module. Existing accepted results were reused; no old audits or full build ran. Exact successful receipts and diagnostic text are adjacent. Main is the user-designated canonical branch and retains the merged Codex, integral and Parshin history.
