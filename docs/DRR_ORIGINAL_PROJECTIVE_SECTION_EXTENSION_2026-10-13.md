# Actual projective sections extend to canonical twists

The original projective denominator and extension proofs now pass against the retained source-exact affine localization and projective-twist families. A genuine section on a standard projective chart yields an actual sheaf map from a sufficiently negative canonical twist. The eventual form supplies such a map for every sufficiently large twist index, with the prescribed original chart coefficient.

Session 71427 checked ProjectiveDenominators, the exact projective part of ChartMapGluing in ProjectiveTwistMapCore, and ProjectiveExtension, followed by the ordinary six-report audit. All reports use only propext, Classical.choice and Quot.sound. The mathematical bodies are unchanged; ProjectiveExtension has only its broad ChartMapGluing import narrowed. The generic ChartMapCore is reused from its already accepted original family, with exact moved-body identity against this branch.

The original ChartMapGluing public imports and documentation are preserved in an atomic compatibility facade that re-exports both exact cores. That facade remains explicitly uncompiled. The source-bound gate used 30 sources and 26 retained families; two existing source-qualified families were copied under the shared lock before the four named checks. Limits remained 180 seconds per source, 6500 MiB and one thread.

The next constructive step combines these actual extension maps with the already checked finite chart generators to obtain a finite global twist presentation. Arithmetic cohomology finiteness and the final DRR identifications remain separate. This is a narrow source-bound acceptance, not a full-branch build.
