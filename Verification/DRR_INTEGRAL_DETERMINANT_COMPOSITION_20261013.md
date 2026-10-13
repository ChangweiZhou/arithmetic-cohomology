# Checked graded composition of integral determinant transport

The original remaining composition declarations now pass through two narrow cores. Their mathematical declaration bodies are byte-identical to the previous source.

`IntegralConeCompositionCore` constructs the genuine composite integral section and proves the stabilized cone identity. `IntegralDeterminantCompositionCore` computes both block-exchange signs and the cancelled negative-identity factor, proves their cancellation against the original graded normalization, and derives equality of the actual integral tensor determinant-line maps under composition. It reuses the already checked finite-index signs, lattice maps and cone transport.

Together with the earlier cone gate, the original section-free transport now has checked identity, composition and chain-homotopy invariance. No composition scalar equality is supplied as a premise.

Three named checks passed under the existing 180-second/6500-MiB single-compiler limits. All nine ordinary reports are limited to `propext`, `Classical.choice`, and `Quot.sound`; ten source-bound prerequisite families were retained without rebuilding.

The original import-preserving compatibility facade remains **uncompiled**. This does not certify the arithmetic curve/finite-model attachment or the relative E/F versus F/E supported quotient-order relation. Detailed evidence stays local.
