# Faltings G0a failed CI: root cause, termination, and action-budget guard

**Run:** https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38101839181

**Final GitHub status:** completed/failure (not stuck). There was no live run to cancel when checked. Job ID 114359194219.

**Actual failure:** At 2026-10-11 01:33:47 UTC the new `ComplexFibreCanonicalScalarMetric.lean` failed elaboration on two local issues:
- line 58: `conj` unknown in the current namespace/imports;
- line 64: `Complex.normSq_eq_conj_mul_self` is a theorem, not a function to which argument `a` can be supplied.
Both errors are syntax/elaboration, not an obstruction to the source mathematical claim. This commit repairs the text, but DOES NOT claim Lean re-verification.

**Why it took minutes to reach two tiny errors:** `lake build RequestProject.Archimedean.ComplexFibreCanonicalScalarMetric` imports `ComplexFibreGlobalScalarDolbeault`, whose transitive chain enters the original geometric manifold/scheme infrastructure. Lake showed a graph of **8083 jobs**. Only about **58 `RequestProject` compiled targets** appear in the logs (the graph count does NOT mean 8083 modules were freshly compiled). Mathlib compiled cache is restored using `lake exe cache get`, but a hosted runner is ephemeral and this workflow has NO cached `.olean` artifacts for `RequestProject`. The first new target was elaborated only after all those missing dependencies had been compiled.

**Precise operational errors:** (1) importing the full original geometric modules into a would-be fast check; (2) conflating `lake build Single.Module` with a dependency-free module check; (3) letting every branch code edit trigger that expensive compilation; (4) not doing the elementary source-level name/arity preflight before paid CI; (5) implementing a scalar unit section before resolving the source-faithful sheaf base-change iso. Git branches do not partition Lean import graphs.

**Immediate containment in this commit:**
- Remove `codex/faltings1984-regularpart-20261010` from this workflow's `push.branches` list, preserving other branches' existing triggers.
- Permit a geometric build on this branch ONLY through `workflow_dispatch` and explicit `allow_geometric_rebuild=true`.
- Skip the Lean installation and Mathlib cache for branch runs where expensive compilation was NOT explicitly authorized.
- Keep the current draft PR and G0a work unmerged until source-level geometric isomorphism and metric transport are proved.

**Future validation protocol:**
1. Put algebraic identities and sign/normalization checks in small Mathlib-only modules; check them without any `RequestProject.Archimedean.ComplexFibre...` imports. Such modules need no cold project dependency build.
2. For geometry-specific conclusions, check exact original definitions and lemmas first and only compile when the source-feasibility audit has identified a credible missing bridge.
3. Build a geometric import closure only on a persistent runner/workstation with cached project oleans, or deliberately run one opted-in GitHub integration check at a gate; do not pay for the same import chain after every minor edit.
4. Once a gate is materially closed, run a limited focused audit including `#print axioms`, then a full-root build ONLY before integration. Never describe an uncompiled proof as verified.
5. Stop after two failed focused attempts at the same geometric gate and report the exact missing statement. No new speculative green metrics to replace an actual scalar/omega construction.

**Math:** `O_X` has canonical unit metric with `||1||=1`. The attached Jorgenson–Kramer supplement defines the canonical probability form `mu_can` from orthonormal holomorphic differentials and defines the Arakelov **omega** residual metric by the diagonal regular part of the normalized Green function. These are not the same measure, and the omega residual metric is still dependent on an actual Green PDE/regular part. The current original sheaf map `complexFibrePullbackUnitHom` is not certified as an isomorphism; G0a is not fully complete.
