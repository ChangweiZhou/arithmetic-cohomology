# Checked narrow regularized heat Mellin remainder

The existing analytic remainder proofs are reused with byte-identical statement
and proof bodies in the narrow scalar namespace. The source comparison records
the old and new hashes, all imports, and the namespace-only body extraction.
The original geometric modules are unchanged.

Spectral heat control gives continuity and the actual positive heat function.
After subtracting the two explicit small-time terms with a finite cutoff, the
genuine remainder has a convergent Mellin transform on a half-plane crossing
zero, and this transform is differentiable there. Local integrability, the
large-time exponential tail and the small-time power bound are proved from
the retained spectral control and two-term expansion.

The four-module project closure and all four ordinary-import axiom reports
pass. Exact evidence and the body comparison are retained in
verification/jorgenson-heat-mellin-remainder-20261012/.

The actual square-torus inputs were independently constructed previously.
Its full spectral-zeta continuation, Kronecker evaluation and elliptic
normalization remain separate obligations; no determinant constant is assumed.
