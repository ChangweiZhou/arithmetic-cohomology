# Final arithmetic integration acceptance

**PASSED — 2026-10-02T10:52:33.951808+00:00**

S3A, S3B (including the finite-projective coefficient requirement), and the supplied Aristotle archive 9 have been semantically integrated using one canonical projective space, `PNTwist`, structure morphism and base-ring action.

## Verified gates

- Real `lake --no-cache build RequestProject`: exit 0, 8,295 jobs, all 269 configured project sources
- All 11 endpoint audit files: 1,088/1,088 requested receipts, only `propext`, `Classical.choice`, `Quot.sound` (or subsets)
- Whole-project initial and final forbidden-source scans passed
- Final source, recursive dependency, pinned compiler/package and artifact hashes verified unchanged
- Requested available S3B regressions passed, including the actual nonzero-kernel resolution over integers

The final result is recorded in [FINAL_ACCEPTANCE.json](verification/FINAL_ACCEPTANCE.json); exact detailed evidence is in [20261002T104848772127](verification/final-acceptance/20261002T104848772127/CHECKS.json). The proof-source checkpoint before final evidence publication is `1c2dce227f294942e4c3dfdd73330c3e0287a475`. Final Git merge metadata is recorded separately without changing accepted proof sources.

## Mathematical outcome

S3A proves actual closed-immersion direct-image exactness, genuine quasicoherence/finite presentation and standard-chart modules, and canonical R-linear cohomology transport in every degree for the arithmetic-curve pushforward.

S3B constructs finite local generators, actual homogeneous denominator clearing, global twisted sections, genuine finite-twist epimorphisms, finitely presented successive kernels and arbitrary finite exact partial resolutions. Every short exact row uses Mathlib's actual cohomology sequence with canonical R-linearity. The finite-projective coefficient construction gives actual tensor sections/sheafness, restriction compatibility, naturality and `H^q(P⊗O(-m)) ≃ₗ[R] P⊗H^q(O(-m))`; no basis or freeness of P is assumed.

Aristotle's actual all-degree projective-twist cohomology, vanishing, finite/free and rank results are adapted to the existing canonical sheaf. Its alternative chart-glued `PNTwist` is preserved only in the immutable supplied archive, not introduced as a competing active definition. The N=1 agreement is genuinely R-linear and has exactly the established additive map.

## Evidence history and scope

The first real target run built 268 project jobs successfully and found one formatting error in the new coefficient audit wrapper: Lean disallows `#print axioms` inside a `module`. Only that wrapper header/public-import syntax was repaired; the original source, hashes and failed run remain preserved.

Ten successful audit modules from that current integration run were reused only after exact source/recursive dependency, pinned runtime, native trace, compiler invocation, artifact and diagnostic matching. The repaired coefficient audit was freshly compiled in the successful corrected run. The final cached target again exited 0. No unchanged audit was rerun merely to produce a second timestamp. All 1,088 requested receipts were checked.

The successful corrected Lake run is `verification/final-acceptance/20261002T103942936244`. Its outer receipt-processing supervisor was deliberately interrupted after Lake success to repair the exact footer boundary in diagnostic extraction; the original partial metadata and tool-confirmed termination annotation are preserved. This does not change the compiler result. The final reconciliation run completed normally with exit 0.

Some existing nonfatal linter warnings are retained in the real Lake logs; no warning cleanup changed accepted proofs. No GitHub-hosted CI run is claimed.

## Explicit limitations

- The optional standard-hyperplane regression was unavailable
- Aristotle's finite/free F2 endpoints retain their `N > 0` hypothesis
- General C7, later duality, Quillen and DRR results are not claimed; [NEXT_INTEGRATION_C7.md](NEXT_INTEGRATION_C7.md) remains a future target

Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` remain pinned. Archive 9 provenance is in [PROVENANCE.json](inputs/newest-aristotle/PROVENANCE.json).
