# Checked actual scalar spectrum, Epstein lattice and completed Mellin

For arbitrary real a, b>0 and real s>1, the actual positive scalar Fourier spectrum is identified with the original punctured integer lattice, removing exactly its single harmonic zero mode. The independently heat-regularized scalar zeta equals (4π²/b²)^(-s) times the original Epstein series. The independently constructed area-one completed theta Mellin then equals (π/b)^(-s) Gamma(s) times that same Epstein series. Neither series nor Mellin transform is defined by these identities, and no eta value is a premise.

## Exact sources and validation

Two existing definitions and all nine theorem statements/hypotheses are preserved exactly. The source-only elaboration repairs normalize reciprocal real powers and complex coercions, spell the complementary subtype explicitly, use a pointwise zero sum, and remove already-closed proof steps. The raw 4π²/b² scale, negative-frequency coverage and unique zero-mode removal are unchanged. The completed-Mellin receiver proof itself is unchanged; its scale-factor helper has only an explicit ofReal_mul rewrite and deletion of a redundant ring command.

Session 49541 checked the spectral-index producer and ordinary audit3. Its later completed-Mellin failure stopped the gate and is preserved. Session 71158 checked only the repaired completed-Mellin producer and ordinary audit2, finishing on 2026-10-15 at 05:14 UTC. All five reports use only propext, Classical.choice and Quot.sound. Every accepted terminal, stdout/stderr, source, configuration and capture hash is recorded in the receipt. Each target used exact own-header imports with 180-second, 6500-MiB and one-thread caps.

- [Source-bound receipt](../../verification/jorgenson-general-period-epstein-mellin-20261015/receipt.json)
- [Spectral-index audit](../../verification/jorgenson-general-period-epstein-mellin-20261015/spectral-index-audit.log)
- [Completed-Mellin audit](../../verification/jorgenson-general-period-epstein-mellin-20261015/completed-mellin-audit.log)
- [Spectral-index core](../../RequestProject/Jorgenson/ForwardOriginalEllipticEpsteinSpectralIndexCore.lean)
- [Completed-Mellin core](../../RequestProject/Jorgenson/ForwardOriginalEllipticCompletedMellinEpsteinCore.lean)

The two original owner modules remove only these moved declarations and import their checked cores, preserving all previous imports and unmoved bytes. Both compatibility facades are explicitly uncompiled. No new unchecked proof body is published in them.

## Remaining mathematical joins

These are convergence-region identities for real s>1. The actual general eta finite part, first Kronecker limit, remaining Epstein/eta continuation joins, auxiliary eta derivative, derivative transfer and raw determinant remain unproved here. The specific previously checked originalScalarZeta_eventuallyEq_scaledAreaAtZero identity, including actual b^s scaling, retains its prior checked status. No whole-branch build or new analytic-continuation result is claimed.
