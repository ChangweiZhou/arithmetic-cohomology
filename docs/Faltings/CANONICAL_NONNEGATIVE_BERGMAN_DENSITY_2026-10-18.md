# Canonical nonnegative Bergman density

The actual holomorphic one-form space now carries its intrinsic Hermitian pairing. The construction corrects the original unit-line frames, proves partition independence, and reuses the checked analytic Serre finiteness theorem.

complexFibreCanonicalBergmanDensity C σ hSmooth i z is constructed from this actual space. Its statement takes no supplied area density, line metric, pairing, orthonormal basis, or finite-dimensionality premise.

Checked properties include smoothness on each chart, nonnegativity, the actual Jacobian transition, basis and partition independence, and total partition-integral mass one when the actual holomorphic space has positive complex dimension. Strict positivity at a point is characterized by the existence of a holomorphic one-form nonzero there.

## Verification

Lean 4.28.0, Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The publication context contains 299 source owners. All 105 affected producers and five audits passed serially; the audits contain 105 standard-only axiom reports and 66 fully printed types. The five audit outputs are byte-identical to the independently reviewed original outputs. Existing source-local resource settings were preserved and recorded.

The publication retains the existing LineCoordinates, ModuleRankFrames, and PullbackLocalFrames Core-owner facades. The only existing source edits are the explicit PerfectPairing.Basic import and removal of an exactly duplicated transition theorem in favor of its authoritative imported owner. No compiled artifacts are included.

The portable source and receipt inventory is docs/Integration/ACTUAL_CANONICAL_BERGMAN_DENSITY_2026-10-18.json; full audit logs are under verification/bergman-density-20261018/.

## Remaining scope

This is a globally compatible nonnegative smooth chart density, with normalized mass under positive dimension. The strict positivity/no-common-zero theorem, a strictly positive SmoothAreaDensity instance, and a measure-on-points constructor are not asserted here. This packet does not claim the global Faltings determinant metric, its normalization, or arithmetic Riemann–Roch.

## Historical source headers

Some preserved source headers describe their original preparation state as source-only or pending checks. Those comments are superseded only for the exact accepted source hashes listed in the checked inventory. In particular, ComplexFibreIntrinsicHolomorphicFormPairing.lean SHA256 6482445ec94dabc81b37c455291a92254a297f71b147a513405343f5796a67b7 passed its intrinsic-pairing audit and the complete 299-source publication-context recheck. No uncompiled candidate is included.
