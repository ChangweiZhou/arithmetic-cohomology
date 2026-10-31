# Checked square-zero field determinant

The original theorem `ArithCoh.SerreLambda.squareZero_det_one_add` is now checked in the narrow module `RequestProject.SerreLambda.SquareZeroFieldDeterminantCore`.

For every finite-dimensional vector space over a field and every actual linear endomorphism `s` with `s.comp s = 0`, it proves `(LinearMap.id + s).det = 1`. The proof factors through the actual image and uses the rectangular Sylvester determinant identity. It assumes no integral basis, algebraic closure, diagonalizability, or trace criterion.

The complete declaration body is unchanged from the published `SquareZeroDeterminantCore`. Its unused project import is omitted only in the new core. The original file becomes an import-preserving compatibility facade; that broad facade has not been compiled in this checkpoint. Its old public imports and all public declaration names are retained.

## Validation

Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; exact source/config and genuine own-header import artifacts were checked before compilation. The producer passed on 2026-10-13 at 19:43:56 UTC, and the ordinary audit passed at 19:44:18 UTC. Only the two named compiler calls ran, under 180 seconds and 6500 MiB per source. The recursive axiom report is `[propext, Classical.choice, Quot.sound]`.

Checked core SHA-256: `19466a0b80a0816bb42d8133a488eee5412c5375e0bdd534c9d8c33de0dfbc77`.
Audit SHA-256: `379b5a4f979f1df5f55a6dbf2bf865927fce167c6c91bce025c4aec37b1c2c5a`.

This closes the field-linear-algebra leaf of the original two-order determinant path. The published generic-fibre determinant-scalar, integral-lattice, and independent-target consumers remain separate validation targets. It does not establish full graded insertion equality or the final DRR theorem.
