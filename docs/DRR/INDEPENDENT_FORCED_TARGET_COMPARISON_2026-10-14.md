# Forced and independent target determinant maps

The two declarations in `IndependentDeterminantForcedTarget.lean` and their ordinary two-declaration axiom audit passed in the focused Lean 4.28.0 / pinned Mathlib runtime on 2026-10-14. Both audit reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

The first theorem identifies the full direct determinant-lattice map induced by the original equivalence `f` with the identity-induced basis-change map from `p.pullback f.symm` to the independently chosen target data `q`. It reuses the accepted full-map coordinate formulas and the literal transported source basis. The second theorem directly specializes the accepted square-zero discrepancy comparison: if `f.symm.comp (e - f)` squares to zero, the full direct map induced by `e` is this same forced-to-independent target map. No equality of bases, prescribed scalar, or independently assumed rank equality is required.

This is a donor-backed algebraic comparison, with all 11 prerequisite producer families retained. It does not certify the broad original R31/R32 geometric import closure or establish square-zero for the original geometric discrepancy. Those actual supported-row and geometric attachments remain separate obligations. The larger general factorization candidate is not needed for this checked consequence.
