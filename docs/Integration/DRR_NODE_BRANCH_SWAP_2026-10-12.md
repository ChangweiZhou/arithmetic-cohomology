# Original node branch swap: signed presentation and determinant coherence

The original signed dualizing branch exchange now descends to the actual
cokernel of `nodeCanonicalMap`. It sends the literal base-ring projection
`q(r)` to `q(-r)`, and therefore acts by **minus one** on every original
cokernel class. Its relation inclusion is compatible with the same signed lift.

The new lattice attachment uses the **original algebraMap** to identify the
base ring and the actual relation ideal with the existing determinant factors.
It conjugates the two original presentation lifts through these canonical
embeddings and proves both transported presentation squares. Tensoring the
generator lift with the inverse dual of the relation lift gives the induced
map on the literal integral determinant line.

Both negative signs cancel algebraically on that tensor/dual line. The
principal endpoint is
`ArithCoh.DRR.Noether.nodeCokernelInducedBranchSwapDeterminant_coordinate`:
it preserves the fixed original coordinate of **every integral determinant
vector**, and thus the same generic canonical section `1`. This is stronger
than equality of lattices, orders, or Picard classes. No norm or absolute value
is used to suppress the geometric minus sign.

Four current producer files and an ordinary sixteen-report audit passed the
unchanged limits. The reported axioms are only `propext`, `Classical.choice`,
and `Quot.sound`. The existing branch-swap prerequisite has one narrowed import;
its complete mathematical body is unchanged.

This proves local same-coordinate coherence for this branch interchange.
The unit-change determinant comparison, arbitrary-chart/global section gluing,
and archimedean comparison remain separate. No whole-branch build is claimed.

See [the exact evidence and limitations](../../verification/drr-node-branch-swap-20261012/ACCEPTANCE.json).
