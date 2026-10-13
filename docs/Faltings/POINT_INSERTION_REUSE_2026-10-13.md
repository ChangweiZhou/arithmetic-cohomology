# Original complex-point insertion reuse (2026-10-13)

`ComplexFibreOriginalPointInsertionFiltration` specializes the checked Mumford
cokernel filtration to the literal two complex-rational-point scheme maps and
the actual pulled-back coefficient sheaf on the original complex fibre. It
proves global sheaf short exactness and both original cokernel projection
squares, including coincident points, without supplied row exactness.

The new producer and its ordinary three-declaration audit passed under Lean
4.28 with the existing 180-second / 6500-MiB limits. All three reports use
only `propext`, `Classical.choice`, and `Quot.sound`. The two checked generic
cores were reused unchanged; no prerequisite was rebuilt.

The accompanying `InsertionKernel` extraction and `Insertion` facade update
are indivisible: all three moved definitions and all remaining facade bytes
are preserved, with just the re-export import added. The broad facade was
not compiled in this narrow check. This preserves its public API and avoids
duplicate declarations while keeping the small original-map interface usable.

Still separate are identification of the total cokernel with the geometric
product-ideal double-point quotient, its supported H1/cohomology attachment,
and the graded determinant/insertion-order identity. No RR or metric-comparison
completion is claimed here.
