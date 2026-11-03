# Wentworth 2008 §3 — geometric Robin defect iteration (2026-10-11)

Base branch: codex/wentworth-branch, following the closed-shift-range
source candidate. This commit stays strictly on the original geometric
real Haar-L² exterior DtN and does not touch other projects.

## Repair

The previous shift-range module imported
`Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict`,
which is absent from the lockfile's Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
Replace it with the extant `Mathlib.Analysis.Normed.Operator.Prod`
for the actual product CLMs; the rest of the earlier import closure
supplies the submodule embedding.

## Derived proof candidate

Let `T` be the original densely-defined real DtN, `Tcl` its
canonical minimal closed graph, and `G0` its genuine smooth
harmonic-exterior boundary/normal relation. A real datum `y` is
a *weak Robin defect* exactly when

    ∀ (v,n) in G0, inner(y,v+n) = 0.

Mathlib's actual adjoint definition and the previously established
dense geometric trace domain identify this with

    y ∈ dom(T*) and T*y = -y.

The new positive-graph Hilbert argument shows: if every such defect
belongs to `dom(Tcl)`, then it vanishes because

    0 = inner(y,y+Tcl*y) = ||y||² + inner(y,Tcl*y) ≥ ||y||².

Therefore the shifted geometric range is dense; the earlier
closed-range step makes it surjective. This is a proof reduction,
not a proof of the remaining geometric regularity assertion.

## Next original-geometric gate

Prove **negative-adjoint-defect regularity** on the true exterior
compact Riemann surface, using weak Robin elliptic regularity and
trace/normal approximation in the GRAPH norm. Merely having
L²-density of smooth traces or a Friedrichs extension does not
establish equality with the minimal graph. The existing
Dirichlet-minimizer trace-convergence theorems control boundary
values, but not necessarily the normal traces in L².

## Certification

All new theorems are source-level candidates, with explicit
recursive `#print axioms` consumers. No Lean toolchain, kernel
build, or axiom output was available in this runtime. Do not mark
the new statements kernel-checked or claim Wentworth's full
bosonization constant. No GitHub Actions workflow was run.
