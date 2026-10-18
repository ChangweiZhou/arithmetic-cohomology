# Checked maximal Hilbert-adjoint product — 2026-10-13

The new `ArithCoh.Jorgenson.ForwardHilbertDiagonal` endpoints in `ForwardHilbertDiagonalAdjointSquare.lean` establish:

- `diagonalGraph_adjoint_complex` and `diagonalOperator_adjoint_complex`: the genuine maximal Hilbert adjoint is the conjugate diagonal operator.
- `diagonalGraph_star_mul_iff`: the full product graph, with the intermediate square-summable vector constructed in both-domain comparison.
- `closedOperator_graph_eq_diagonal` and `closedOperator_adjoint_composition_graph`: transport to a separately constructed closed operator using a complete Hilbert basis, actual mode eigenpairs and coefficient equations on its whole graph.

No boundedness of the multiplier or positivity/zero-mode exclusion is assumed. This is a maximal-domain result, not merely an eigenvalue calculation. Applying it to the original geometric odd-spin operator and its independently closed scalar Laplacian remains a separate step, detailed in the live gap ledger.

The exact producer and ordinary five-report audit passed at 03:12 UTC with only `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; two compiler calls, unchanged 180-second/6500-MiB bounds, one unchanged project prerequisite reused. The first attempt failed only because a final `rfl` followed a rewrite that had already closed its goal; the failed source and receipt are preserved locally.

Producer SHA256: `e05722055f896474a3aa24bec71c969448af453a6c136553a39226462873ad95`.
Audit SHA256: `7dacbcd056591aa094d3ebc9b9d9bce84618d3e748e5a45c73f9e4d47613c5b3`.
Local terminal receipt SHA256: `98f68227a78a6279b9a436d5140779f06948bd1d4478e3b1a696be2e9fa31775`.
