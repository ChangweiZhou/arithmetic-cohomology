# Original insertion-kernel restriction and local frames

Checked the actual adjunction-unit kernel under coefficient isomorphism and open restriction. `twistDownRestrictionIso` compares the original restricted kernel with the original insertion on the restricted scheme; `twistDownLocalUnitFrameIso` uses an actual coefficient frame to compare it with the original unit kernel.

`locallyRankOne_twistDown_of_unitKernelFrames` now derives local frames of that same twist from the coefficient's own local frames and frames of the actual unit kernel. Restriction preservation is derived from literal underlying-presheaf precomposition. No tensor-sheafification compatibility or row exactness is assumed.

Both producers and the ordinary five-declaration axiom audit passed under the shared bounds. Reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The checked cut has ten project sources and reuses eight retained prerequisites.

The original complex-point ideal frames are already checked. Their canonical attachment to the unit kernel, and the resulting first-quotient H1 theorem, are the next integration step. This note does not claim the global product-ideal comparison, determinant insertion coherence, or final Faltings Riemann–Roch theorem.
