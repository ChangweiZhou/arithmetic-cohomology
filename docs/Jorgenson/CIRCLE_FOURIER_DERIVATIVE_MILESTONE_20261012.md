# Checked genuine circle derivative Fourier multipliers

For actual continuous functions on R/Z whose real lifts satisfy the
ordinary derivative equation, integration by parts on the period interval
proves the precise first Fourier multiplier 2*pi*i*n. Repeating the
identity proves the second-derivative multiplier (2*pi*i*n)^2.

The boundary term vanishes by the actual quotient periodicity. No
nonzero-frequency division is used; the zero coefficient is included and
a regression example proves that every such derivative has mean zero.

This one-project-module producer and its ordinary-import audit passed
Lean 4.28.0 with two standard-only transitive axiom reports and one
example. Exact sources, compiler rows and genuine no-build setup
provenance are in verification/jorgenson-circle-fourier-derivative-20261012/.
The failed earlier endpoint simplification is preserved locally; the
accepted proof uses typed rewrites with unchanged compiler limits.

Two-dimensional Fubini and partial derivatives, full smooth-domain
Laplacian comparison, geometric volume and the determinant constant
remain separate gates. No spectral identification is assumed here.
