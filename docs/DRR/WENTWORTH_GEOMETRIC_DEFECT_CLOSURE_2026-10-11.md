# Wentworth 2008 §3 — actual Robin deficiency: source graph versus minimal closure

Branch: `codex/wentworth-branch`. Iteration based on `12169384782cd97ec2a16568974ca5fb34c22bb1`.

## New source-level mathematical assertions

Let `T` be the ORIGINAL densely-defined REAL geometric exterior DtN
obtained from globally smooth harmonic exterior representatives,
`G=T.graph`, and `Tcl=T.closure`. Let `S` be the original minimal
CLOSED graph's shifted sum map `(u,n) ↦ u+n`.

The exact weak Robin condition for a real boundary datum y is

    forall (u,n) in G, inner(y,u+n)=0.

Unlike the earlier one-sided residual statement, the new sources
explicitly prove that this holds if and only if it holds for every
pair in `Tcl.graph`. The key is the original proved closability
and continuity of `inner(y,u+n)` in the graph product topology.

Thus the full closed deficiency space is exactly

    D = Ran(S)^perp
      = { y ∈ E | original geometric weak Robin condition }
      = ker(T* + I),

with the last equality already established by the previous
`...ShiftDefect` producer. D is a CLOSED real Hilbert subspace.
No additional defects arise from taking the minimal graph closure.

The prior projected solution `p_f ∈ Tcl.graph` and residual
`r_f=f-S(p_f)` now obey the sharper exact identity

    r_f = P_D f;    ||r_f|| <= ||f||,

where `P_D` is the genuine orthogonal projection onto the
original-surface deficiency subspace. The previous constant-graph
proof gives `⟨r_f,e0⟩=0`.

Because the shifted range is closed, exact Robin solvability
for every f is equivalent to `D=0`. This is a concrete closed
operator target, not an assumption that positive symmetric
operators are self-adjoint.

## Remaining *geometric* work

The source is a Hilbert-operator reduction. It does NOT solve
`D=0`: the concrete next analytic lemma is an elliptic
Robin graph-core/normal-trace approximation theorem that turns
`T* y = -y` into membership of `dom(Tcl)`. Current
Dirichlet-minimizer proofs show *boundary value* convergence,
not convergence of the exterior normal in circle L². That
specific second-component gap prevents identifying the
separately constructed global weak Dolbeault resolvent with the
exterior DtN resolvent. Nothing here claims the BFK or bosonization
constant.

## Acceptance

Two minimally importing Lean producer files, separate recursive
axiom audit. No `sorry`, `admit`, or external analytic hypothesis
added to the new theorem statements. No local Lean toolchain,
no pinned build/CI, and no checked axiom receipt. All new
theorem bodies are SOURCE-LEVEL CANDIDATES pending kernel
verification. Preserve other agents' work and avoid broad imports.
