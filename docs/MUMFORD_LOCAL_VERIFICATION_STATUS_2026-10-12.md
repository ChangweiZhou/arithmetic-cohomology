# Mumford branch: local verification status

12 October 2026

The following results have passed focused, source-bound local Lean checks and ordinary recursive axiom audits:

- The original conormal differential on the smooth complex fibre is injective on the actual affine charts and is globally a monomorphism. Together with the original cokernel construction, this gives the actual short exact conormal sequence.
- The original affine conormal module is finite projective. Its local rank is derived from the actual ambient and quotient bases: the conormal rank plus one equals the ambient dimension.
- The two original divisor insertions give a genuine cokernel filtration. On affine charts, the original section modules form the proved short exact row.
- The literal insertion cokernel is canonically isomorphic to the supported restriction quotient, and this comparison preserves the original quotient projection.

The audited endpoints use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorry` or custom axiom was used in these checked results. These are focused checks, not a claim of a successful full-project build.

## Publication and remaining work

The checked Lean proof additions and their ordinary Lean audit files summarized above are published with this note. Existing prerequisite sources are retained. At the user's request, the detailed source-bound verification records remain local and are not included in this source-only publication. This note summarizes those local checks; it does not replace their detailed evidence.

The full canonical Mumford isomorphism and end-to-end arithmetic DRR are not yet certified complete. The determinant/adjunction attachment and the general-line-bundle finite-model and coherence steps remain open. The next supported-quotient cohomology attachment is still in progress.
