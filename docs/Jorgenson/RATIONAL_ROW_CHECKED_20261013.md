# Checked reciprocal-quadratic row — 2026-10-13

`ArithCoh.Jorgenson.ForwardKronecker.quadraticRow_hasSum` in `ForwardKroneckerRationalRow.lean` now passes Lean 4.28.0 / Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. For every real `m > 0`, it evaluates the convergent complex series with terms `1 / (m² + (n+1)²)` as
`π/(2m) · (1+exp(-2πm))/(1-exp(-2πm)) - 1/(2m²)`.
The proof uses the actual cotangent Mittag-Leffler series; no row value is assumed. The repair adds `sub_eq_add_neg` to the existing quadratic-factorization simplification. Statements and imports are unchanged.

The producer and ordinary `JorgensonKroneckerRationalRowAudit` passed at 03:01 UTC, with one report containing only `propext`, `Classical.choice`, and `Quot.sound`. Each source used the unchanged 180-second/6500-MiB limits. There were no prerequisite project compiler calls. Non-fatal tactic lint warnings remain. Detailed setup, source, artifact and terminal records are retained locally.

Together with the checked eta-log-product leaf at `3097c42e`, this supplies another verified input to the square Kronecker chain. The downstream spectral finite part and determinant consumers are not covered by this check. The latest source ledger at `0ab56f73` additionally leaves intrinsic smooth/Sobolev spin-line Dolbeault identification, full maximal-domain `4D†D` comparison, canonical genus-one Quillen normalization and compact-family degeneration open.

Producer SHA256: `1af00c85035b40e6136ee018bd1295f4635a32cbf5a587a9c8668cbe1e08c356`.
Audit SHA256: `5b74f9e5749826c457d8ed4aca87a13a1f23a4f52592b4ec7f2ab42c6a2e702e`.
Local terminal receipt SHA256: `4e272f8381e2c27d16086ed3ba03e25df6c3ec84aa7438f1fdf4fbed1bb0cec9`.
