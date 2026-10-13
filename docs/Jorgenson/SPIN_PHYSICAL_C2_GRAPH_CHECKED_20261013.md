# Physical homothety-scaled C² graph

`ForwardSpinCoverPhysicalClosedGraph` now passes its own producer and ordinary five-report audit. This validates the module whose full-basis extraction facade was explicitly uncompiled in the earlier physical-basis package. Its existing public basis import is retained.

The checked graph is the actual reduced-complex C² differential graph transported by the proved physical L² homothety, with the second component scaled by1/L². The pair map is a homeomorphism, its image commutes with graph closure, and directly differentiated plane waves have the original covering eigenvalues. The real length-square identity is explicitly carried into the complex coefficient calculation.

The bounded checks passed on 2026-10-13 with only standard Lean axioms. The retry renamed an old local identifier that contained a reserved lambda token. The complete physical scalar spectral-graph/closed-operator characterization is the next check; this package does not yet validate that downstream module.

The graph is defined here by genuine homothety transport. Its intrinsic spin-line/(0,1)-form interpretation, smooth/Sobolev domain comparison and canonical Quillen identification remain separate. No full-branch build is claimed.
