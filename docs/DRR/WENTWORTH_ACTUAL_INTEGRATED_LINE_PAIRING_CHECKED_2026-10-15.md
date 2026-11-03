# Actual finite integrated line energy and pairing checked

## Finished endpoint

The actual original smooth global line-section carrier now has finite scalar and dbar energies and a positive-definite complex mixed integral pairing. The carrier is `complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤`, with explicit generic smoothness of relative dimension one. The endpoint declarations retain the supplied finite frame partition P, smooth positive area density A where used, and smooth positive coefficient metric H.

The scalar and dbar chart densities use the original section coefficients and original global dbar. Multiplication by the actual supported partition weights gives continuous, compactly supported, integrable functions on the complex plane. Their finite sums of Lebesgue integrals are nonnegative. The scalar energy is zero exactly for the zero global section, is positive for a nonzero section, and scales by the squared complex norm. No definiteness claim is made for the dbar energy.

The mixed pairing integrates the conjugate of the first original coefficient times the second, with the supplied area and metric weights. Its mixed summands are integrable; its diagonal is the scalar energy. Conjugate symmetry, additivity and conjugate linearity in the first argument, together with scalar-energy definiteness, construct `InnerProductSpace.Core ℂ` on that actual carrier.

## Source-bound verification

Session 75913 passed all three producers and the focused audit on 2026-10-15, finishing at 15:12:27 UTC. All nine exact axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. Each target used its own genuine-header setup under the standard 180-second, 6500-MiB, one-thread limits and first-failure stopping. The contemporaneous release record was clean.

Metadata session 55857 rehashed 11,307 resolved import artifacts without a proof compiler call. The 114-source closure retains 110 accepted prerequisite families and 1,540 pinned artifact facets. All 114 current source hashes and three configuration pins were rechecked for this publication; all direct project imports match the bound graph. The 110 prerequisites and the unchanged `ComplexFibreLineEnergyDefinite` and `ComplexFibreIntegratedLinePairing` producers are byte-exact at the parent commit. They are not redundantly rewritten.

The first attempt, session 22846, failed in the initial energy producer because partition chart-support identifiers were unavailable. It passed no producer and did not run the later consumers. The successful repair adds exactly one direct public import of the already accepted `ComplexFibrePartitionChartSupport`. Every other byte of that producer is unchanged. The new focused audit is the only other Lean-file change. The failed evidence remains separate from the successful source-bound retry.

See the [compact receipt](../../verification/wentworth-actual-integrated-line-pairing-20261015/receipt.json) and [full audit output](../../verification/wentworth-actual-integrated-line-pairing-20261015/audit.log). The receipt pins all sources, configurations, toolchain, terminals and stdout/stderr, and records the exact nine audit targets. Publication preparation did not run another compiler. No whole-branch build is claimed.

## Remaining joins

This closes the finite integrated energy, scalar definiteness and mixed-pairing consumer gap recorded at the preceding change-of-chart milestone. P, A, H and generic smoothness remain explicit supplied inputs; the result does not select a prescribed physical or Arakelov normalization. Partition independence and normalized total mass are not established here. An inner product core is not a completed-L2 or Hilbert-space identification. Closed or weak adjoint domains, physical Green/RQ comparisons, cohomology and determinant joins remain separate requirements. Existing explicitly uncompiled compatibility facades are unchanged and excluded from this check.
