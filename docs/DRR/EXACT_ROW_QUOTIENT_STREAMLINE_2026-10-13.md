# Original exact-row quotient: narrow integration

The exact-row data and the native image-quotient equivalence now live in
`RequestProject.DRR.InsertionMaps.ExactRowQuotientCore`, with only two
explicit Mathlib imports. The existing determinant-row and geometric S6
comparison modules reexport these same declarations without dropping any
of their original imports.

The quotient map is the original row projection over an arbitrary
commutative ring; no splitting, projectivity, field, or chosen determinant
scalar is added. Two incoming API issues are repaired: the pinned exactness
equality needs reversal, and the projection equation closes definitionally.

Verification: the exact core producer and its ordinary-import recursive
axiom audit passed under the unchanged 180-second / 6500-MiB per-source
limits. Both reports list only propext, Classical.choice and Quot.sound.
No project prerequisite was built. The two import-preserving compatibility
facades are uncompiled; the geometric S6 specializations, finite-model
towers, graded insertion-order identity and branch-wide integration are
not certified by this check. Detailed evidence remains local.

Reuse: `ExactRow.imageQuotientEquiv` and its `_mk` equation supply the
actual quotient-projection component consumed by
`ExactTwoTerm.imageQuotientChainMap` in the existing S6 comparison. The
interface is equally available over complex scalars once an actual exact
linear row is supplied; arithmetic Cartier geometry does not automatically
provide such a row at arbitrary complex points.
