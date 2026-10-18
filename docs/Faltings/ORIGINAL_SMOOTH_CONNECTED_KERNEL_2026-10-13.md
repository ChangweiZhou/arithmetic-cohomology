# Original smooth scalar kernel and the RR Green path

Checked 2026-10-13: the unchanged producer and ordinary audit passed. All six
audit reports contain only propext, Classical.choice, and Quot.sound.

The unchanged `ComplexFibreScalarHolomorphicConstants` source proves that the
original smooth scalar Dolbeault kernel consists exactly of literal constants
under explicit preconnectedness of the original complex fibre. Its supporting
steps establish the genuine complex manifold and holomorphic/local-constant
properties, rather than assuming scalar-kernel identification.

This addresses a named input to the horizontal RR rule: after the separately
required weak-to-smooth theorem, it identifies the closed scalar kernel used by
the normalized mean-zero Green inverse. Compact resolvent, Green regularity,
the canonical-area identification, and the norm comparison for the original
`arithmeticInsertion` remain separate obligations. The two-chart O(p) metric
candidate has not been compiled.

The audit is checked in the retained narrow G source lineage. In this branch,
`AlgebraicFibres` uses the existing `PullbackLocalFramesCore` extraction instead
of the old facade. The import-only change, moved declaration bodies, and facade
remainder were compared exactly. This gate does not recompile that receiving
import graph or certify the full Faltings Riemann–Roch endpoint.
