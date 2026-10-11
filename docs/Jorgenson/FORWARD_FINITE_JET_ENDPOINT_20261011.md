# Jorgenson forward milestone: finite regular-jet endpoint

The full Theorem 2.4 remains OPEN. Its printed all-node log-log statement
fails on separating nodes with nonzero theta constants, as already
documented in THEOREM24_SEPARATING_COUNTEREXAMPLE_20261011.md.

This source-level addition defines the finite regular coefficient jet and
its primitive. The primitive vanishes at the node; the exact crossing
endpoint is a finite sum of positive powers of tau. Hence fixed finite
regular jets contribute no standalone log(tau) term. The logarithm
arises from dz/z and its normalized residue; neither this fact nor
the local normalized residue supplies a globally A-normalized family.

NEXT substantive producer: a global solution of the normalized
differential matching/jump problem on the actual compact plumbing
surface, with uniform collar estimates. Only that can construct Fay's
period matrix asymptotic rather than assume it. Then prove theta
characteristic transport and the nodal-case decomposition.

Lean status: new theorem proofs are source-only, not compiled.
The separate existing local numerical audit checked 500 finite-jet
path integral examples; those tests do not establish kernel correctness.
No GitHub Actions were run.