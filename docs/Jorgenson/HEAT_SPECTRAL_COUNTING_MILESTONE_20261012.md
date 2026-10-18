# Checked narrow heat-to-spectral-counting proof extraction

The existing scalar counting proofs are reused with unchanged statement and
proof body bytes, under the narrow scalar heat/zeta namespace. Only the
project import, explicit tactic import and namespace differ. Both original
and extracted source hashes, body identity and import changes are retained.
The old geometric source is untouched.

From quantitative heat control, every bounded spectral interval has finitely
many full-multiplicity indices. The heat bound then supplies the explicit
linear counting estimate. Neither an eigenvalue ordering nor a counting
asymptotic is supplied as a hypothesis. This generic leaf feeds the positive
gap and Mellin convergence steps.

The two-module closure and three ordinary-import transitive axiom reports
pass. Exact evidence and extraction comparison are retained in
verification/jorgenson-heat-spectral-counting-20261012/.

The actual torus spectral-control record is already constructed separately.
Spectral-zeta continuation and determinant evaluation remain downstream.
