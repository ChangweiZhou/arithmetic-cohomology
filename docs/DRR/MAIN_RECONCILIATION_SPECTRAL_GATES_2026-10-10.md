# DRR integration ledger — main reconciliation and independent proof gates
Date: 2026-10-10

## Authoritative branches and nonduplicate contributions

Latest reconciled `main`:
`a3b00ad655928705884d244f8e3803e9c52c8a02`.

Broad experimental branch:
`codex/drr-spectral-determinant-line-bridge-20261010`,
draft PR #10, **not validated or merged to main**.

Upstream integration commits on PR #10:
- `107cc29780b3974812c1a660c34a65e5b0e9a496` — two-parent merge of
  `main@44e405afa5aaa939ffa5c1665bed42f44e941a04` (16 Wentworth additions);
- `d18e750a616da53a4ecbe7e7cbb566dc926c2b87` — two-parent merge of
  `main@a3b00ad655928705884d244f8e3803e9c52c8a02` (15 Faltings additions).

Both merges were made from the original upstream blob hashes, with a
repository tree base and a verified zero pathname overlap against PR #10.
Neither rewrites nor duplicates the accepted Wentworth/Faltings code.

**Do not reprove** accepted upstream:
- genuine finite weak harmonic H¹ / cokernel and compact adjoint graph
  (`ComplexFibreIntegratedFiniteWeakH1`, October 9 checked);
- normalized actual positive *individual eigenspace* isometry
  (`ComplexFibreIntegratedPositiveDegreeIsometry`, October 10 checked);
- genuine degree-zero compact resolvent spectrum, heat/zeta continuation,
  zero-index = actual harmonic degree-zero dimension and determinant scaling;
- newly merged Wentworth finite Fourier/transfer `ℓ¹` and Green-energy
  Galerkin theorems; these do not build the full geometric extension
  operator on a punctured Riemann surface;
- newly merged Faltings *finite graph* Poisson/Green/tent/intersection
  and RR-variation lemmas; these do not identify a semistable fibre's
  intersection matrix with the graph or construct the geometric metric.

## CI finding and exact repairs

The original prefix build [run 38071051615](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38071051615)
failed *only after accepted dependencies built*, in
`ComplexFibreIntegratedPositiveOneSpan.lean`:
- partial map used as a direct `congrArg` function
  (FunLike synthesis failed);
- two `rw` tactics on unreduced `(fun i => ...) i` beta-redexes.

Commit `b95bced271fe5f31e26451b6581f738f52405094` repairs
the partial-map congruence through an explicit lambda and reduces the
beta-redexes before rewriting. These are **proposed source fixes**, not
yet verified. [Prefix rerun 38072964211](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38072964211).

The independent full-build log also identified failures in the
**original TT* zero eigenspace** producer: illegal projection syntax
in a quoted local notation, a notation-expanded namespace prefix,
and an inappropriate general `map_zero` rewrite.
Commit `3d05d95b2d86662107b1d87462c9661c87a36d21`
replaces the local notation with the exact accepted continuous-linear
map projection, uses `Submodule.mem_orthogonal`, and invokes
`LinearPMap.map_zero`. Again, these are source-level repairs.

## Isolate and merge only what the Lean kernel checks

Independent clean branch:
`codex/drr-one-zero-eigenspace-20261010`, based on checked
`main@44e405a`, draft [PR #18](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/18).

This PR contains **only three files**: the original degree-one zero
eigenspace equality with the actual orthogonal weak harmonic subspace,
a two-endpoint `#print axioms` audit, and a focused Lean workflow.
Its import closure contains no uncompiled positive-spectrum file.

[Isolated CI run 38073322906](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38073322906).
**It must not merge before compiler success and inspection that all
printed logical dependencies are standard.** After merging, drop the
identical source from the outstanding PR #10 diff by reconciling the
new accepted main history; do not maintain two versions.

The broad branch remains a **draft**, with explicit compiler gate
`ComplexFibreIntegratedPositiveOneAudit`. Its genuinely new
nonduplicate targets are:
- positive resolvent eigenbasis derivatives spanning the original closed
  degree-one dbar range;
- exact Gram/orthonormality, full degree-one basis by adding the
  **already accepted finite harmonic H¹**;
- original unbounded TT* eigen-equations on that basis;
- spectral *numerical series* McKean–Singer index shift
  `Theta1_spec(t)-Theta0_spec(t)=dim(weak H¹)-dim(weak H⁰)`;
- uniqueness of bounded operators on the actual full Hilbert basis.

**No operator-semigroup trace or Quillen equality** is inferred from a
numerical spectral identity. Actual degree-one heat-semigroup
functional calculus, degree-one trace-classness, smooth/coherent GAGA,
global Mumford integral normalization, Bott–Chern variation and
geometric Quillen metric remain separate proof fronts.

Status is contemporaneous and CI may progress: read exact linked runs,
not this document, for completed results.


## New reconciliation/CI update (same date)

Updated `main` advanced further to
`1c84b15ad6aabfdba6c8ee8194ca6511af5274e1`, adding five checked
Wentworth finite Galerkin Neumann/transfer files. These were incorporated
intact into the broad branch by two-parent merge
`1b232a7c23e7446578057240a545c4105d6d7695`. No common pathname
was changed or duplicated. This new finite matrix operator identity
does not produce the genuine geometric infinite-dimensional boundary
extension or geometric Quillen torsion.

The *second* original span CI run
[38072964211](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38072964211)
finished **failure**, but reduced three elaboration errors to exactly one:
`PositiveOneSpan.lean:89` required
`LinearPMap.map_smul T _ _`, not generic `map_smul T _ _`
(`LinearPMap` is not a `FunLike` instance expected by the latter).
This focused nonmathematical repair is committed in both broad and
isolated branches; its identical new source blob is
`d826987e87ccc30f5de620f1ac761f33862da3ea`.

The new clean, updated-main [PR #19](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/19)
contains exactly the source `PositiveOneSpan.lean`,
`PositiveOneGram.lean`, their four-endpoint standard-axiom audit,
and branch-specific pinned-Lean workflow. It does not import any
other draft module. The post-repair CI is
[38074526263](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38074526263).

The zero-eigenspace clean [PR #18](https://github.com/ChangweiZhou/arithmetic-cohomology/pull/18)
remains independent, with focused CI
[38073322906](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38073322906).
Its source blob `1a77173716c1b35a0f2b8c9a7a5700c3c3388d1a` is byte-for-byte
identical to the broad branch version. The isolated positive span and
Gram blobs also match the broad branch exactly. No parallel proof
divergence is being maintained.

**Merge order:** only after separate successful Lean builds and
standard-only `#print axioms` inspections, merge #18 and #19
independently into main, then merge that *accepted* main history back into
the broad branch. Do not merge the other still-uncompiled full degree-one
Hilbert-basis/heat/zeta/Quillen draft files as an undifferentiated PR.
