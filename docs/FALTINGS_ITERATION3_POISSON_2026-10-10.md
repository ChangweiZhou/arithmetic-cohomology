# Faltings iteration 3: build the actual finite graph Poisson producer

**Date:** 2026-10-10
**Branch:** `codex/faltings-poisson-existence-20261010`
**Base:** `main@c7eef98bec19e7a9483cd75fc5988800a4ae1cbf`
**Verification status:** VERIFIED. [Focused GitHub Actions run 38077161658](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38077161658) passed on executable source commit `70f34da042f0e1e99777422560533f85aad1a119`: combined Faltings Lean build, 49 selected kernel-axiom receipts (only `propext`, `Classical.choice`, `Quot.sound`), and source scan of 2,801 files with zero forbidden escapes.

## Reconciliation with the new main

The newly integrated main has a full 10,818-job Lean build with 657 originating declarations audited, according to
`docs/MAIN_INTEGRATION_ROUND2_2026-10-10.txt`.
Its recent additions include projective-surface Mumford geometry, degree-one spectral/Quillen machinery, and a separate early-stage
Faltings analytic-defect bridge. We do NOT reconstruct those objects here.

The two earlier Faltings PRs are **already on main**:
- PR #16: finite Green/annular corrections and arithmetic intersection reductions.
- PR #20: checked connected fibre intersection radical, the arbitrary finite-cycle projection, and the uniform `2 * ||x||_1` coordinate bound.

The remaining finite-graph obstruction was not the projection calculation. It was **the existence of the unit Poisson potentials**, previously supplied as the existing `PrymCommonCover.UnitPoissonSystem` structure. We build those potentials rather than adding another model of a solved Poisson equation.

## New exact proof targets

The new file `RequestProject/Faltings/FinitePoissonExistence.lean` is designed to:

1. Prove `sum_v Delta u(v)=0` from the existing real edge-divergence/cut identity.
2. Construct a pinned Laplacian linear endomorphism `L_b : (V -> R) -> (V -> R)` by replacing the equation at one anchor vertex `b` with `u(b)=0`.
3. Prove `ker L_b=0`: if the off-anchor Poisson equations vanish, zero total Laplacian recovers the anchor equation; the actual Dirichlet energy vanishes; the **existing checked connected graph radical** forces the potential constant, and the anchor condition makes it zero.
4. Invert `L_b` using Mathlib's finite-dimensional injective-endomorphism theorem.
5. Apply the inverse to `delta_p-delta_q` with the anchor coordinate set to zero; use zero total source to prove the full Poisson equation, including the anchor coordinate.
6. Construct an **actual** `UnitPoissonSystem` without any Poisson existence/solvability assumption, for every connected finite oriented graph and arbitrary positive edge lengths.
7. Instantiate the already proved s-weighted projection on the graph using that producer and inherit its exact cycle-space range, idempotence, and uniform coordinate bound.

The hypotheses are now only: finite vertex/edge types, positive lengths, a chosen anchor vertex, and connectivity via the **existing** `Faltings.EdgeReachable` relation. No new generic finite-graph analytic axiom is added.

**Still unproved:** the semistable Riemann-surface residue/period identification and uniform analytic error estimates in Faltings (2021), Theorem 7. This iteration has finite graph/linear-algebra scope only.

## Source-sign correction, 2021 page 83

The rendered original p. 83 prints
`-6 log(det Y)` in Theorem 7 and `-6 log(s_e)` for a single loop.
The newly integrated source `Faltings/Degenerating/MetricDefectBridge_Defs.lean` accidentally wrote `+6` in its prose and `loopNodePrincipal`. We correct that explicit coefficient without attempting to replace its analytic-data interface by a proof.

A new `Faltings/Degenerating/PrintedSignRegression.lean` identifies the **symbolically specialized** corrected loop principal with the previously checked `oneLoopDeltaModel` when the model period determinant parameter is set to `s_e`. This substitution is only algebra; it does not prove the geometric period determinant asymptotic.

## Reproducible acceptance

Reusing `.github/workflows/faltings-check.yml`, with no new parallel workflow:
```bash
lake exe cache get
lake build RequestProject.Faltings
lake env lean RequestProject/Faltings/Audit.lean
python3 scripts/check_source.py
```

Passing proves the exact declared propositions and selected axiom dependencies. It does not by itself certify any of the full two Faltings papers, a geometric Riemann-surface comparison, Quillen isometry, or an external semantic comparator.

## Accepted result and remaining frontier

The explicitly pinned Laplacian was proved injective and inverted, constructing
a genuine `UnitPoissonSystem` for every nonempty connected finite graph with
arbitrary positive lengths. The constructed projection has exact cycle-space
range, idempotence, and the existing coefficient estimate; the electrical
current and projection were proved independent of the arbitrary pinned
vertex. No new axioms or "already solved Poisson equation" structure is
among the endpoint hypotheses.

The corrected signed loop principal is cross-checked against the prior
Lean one-loop model. This is a **source normalization fix**; the more
ambitious `FaltingsDegenerationData` object on main still *takes* Theorem 7
as data, and `delta_bounded_below` reads back its explicitly supplied
`bounded_below` field. It is not an analytic proof and should not be
advertised as one.

**Next finite-graph target:** Faltings (2021), Corollary 3/remark p. 75,
the uniformly bounded perturbed linear system, from the now proved
weighted projection and a quantitative coercive form estimate. The
graph-to-complex-analytic period/residue and asymptotic comparisons
remain separate and substantially harder.

The passing CI is a focused Faltings import build, not a new full-project
acceptance run or an external semantic comparator.
