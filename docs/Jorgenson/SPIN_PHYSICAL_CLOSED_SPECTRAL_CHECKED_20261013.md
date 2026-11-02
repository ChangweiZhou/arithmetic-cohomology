# Original physical covering scalar operator

`ForwardSpinCoverPhysicalClosedSpectral` and its ordinary nine-report audit passed bounded checks on 2026-10-13, using only standard Lean axioms.

For each original x/y/diagonal physical double cover, the homothety-transported C² differential graph closure now equals the maximal Fourier coefficient graph on its actual normalized Euclidean L² space. The original operator constructed from that closure is closed, densely defined and self-adjoint. Its complete physical Fourier basis has the original covering eigenvalues; the finite eigenpair span is a graph core. No completeness or graph-equality premise is supplied.

The check reused the proved physical quotient, area, geometric L² homothety and complete basis. Repairs were limited to the precise retained import, real-to-complex length-square normalization, homeomorphism rewrite/API syntax, and local-alias normalization. No resource limits were raised and no full-branch build is claimed.

The actual closed deck-odd restriction is the next producer. Identifying the resulting scalar-coefficient Wirtinger operator with the intrinsic spin-line Dolbeault operator, its (0,1)-form target metric and smooth/Sobolev domain, and the canonical Quillen comparison remain separate mathematical work.
