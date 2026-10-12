# Checked unbounded diagonal graph and finite-mode core

For a complete complex Hilbert basis and any complex multiplier family,
the new producer constructs the maximal coordinate graph by the equations
`<e_i,y> = mu_i <e_i,x>`. Its domain is produced from that graph; no global
boundedness or everywhere-defined operator is asserted.

The graph is closed because each coordinate equation is closed. Completeness
of the basis makes it single-valued. Every basis eigenpair belongs to it,
so the resulting partially defined operator has dense domain. Finally,
simultaneous convergence of both Hilbert expansions proves that the graph
is exactly the closure of the finite eigenpair span. This is a genuine
finite-mode graph-core theorem, including convergence of the output.

One Mathlib-only producer and its exact ordinary-import audit pass Lean
4.28.0. All seven transitive axiom reports are standard-only; two zero-mode
regression examples pass. Sources, bounded compiler records, logs and
genuine no-build setup provenance are retained in
`verification/jorgenson-hilbert-diagonal-graph-20261012/`.

This generic construction is not an identification of a geometric Laplace
operator. The actual quotient differential graph must still be computed
from the previously differentiated finite trigonometric functions, then
identified with this graph. Self-adjointness for real multipliers, geometric
metric and volume normalization, and the Kronecker determinant remain
separate gates. No elliptic anchor or paper endpoint is claimed.
Only the exact accepted source hash supersedes its candidate header.
