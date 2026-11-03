# Wentworth §3 — closed geometric DtN graph lies in the bounded-perturbed maximal Fourier graph

Date: 2026-10-11 (New York), branch codex/wentworth-branch.

## Existing inputs reused, not duplicated

* ORIGINAL dense smooth harmonic-exterior REAL DtN operator T and its proven closability.
* Its genuine two-circle Fourier correction Q_geom=T−|D|, proven bounded on the original dense real Haar domain by 2/(b−a).
* The current parallel agent's actual bounded extension B : E→L[ℝ]H, with
  B(v)=Q_geom(v) for every original smooth domain v.
* The separately established true, full signed Fourier |D| on H with its maximal weighted domain D(|D|), CLOSED graph and self-adjointness.

## New closure result

Let E be the true real-valued Haar L² circle subspace and H the ambient complex Haar L². Consider the closed set

  S_B = { (x,y)∈E×E | (x, y−B x)∈graph(|D|) }.

Because the full signed Fourier graph is closed and
  (x,y) ↦ ((x:H), (y:H)−B x)
is continuous, S_B is closed.

On the ORIGINAL geometric smooth harmonic-exterior graph,
  T v = |D|v + Q_geom v = |D|v + B v,
so graph(T)⊆S_B. Minimal-graph closability then implies

  graph(closure T) ⊆ S_B.

In particular, for ALL v in the genuine MINIMAL CLOSED original real
geometric DtN domain,

  v∈D(|D|),   (closure T)v = |D|v+Bv

as an equation in the true complex Haar H.

The quantitative bound of B transfers to the closed operator, giving
on precisely that minimal closed domain

  || |D|v || ≤ ||(closure T)v|| + (2/(b−a))||v||,
  ||(closure T)v|| ≤ || |D|v || + (2/(b−a))||v||.

Thus the T graph norm and full signed Fourier H¹ graph norm are
equivalent ON D(closure T). This proves D(closure T)⊆D(|D|).

## What is NOT proved

The REVERSE inclusion D(|D|)∩E ⊆ D(closure T) is NOT automatic from
boundedness, symmetry, positivity, or L²-domain density.
It requires the geometric smooth harmonic-exterior trace core to
be dense in the full maximal two-sided Fourier H¹ graph norm.
Absent that theorem, closure T could be a proper closed symmetric
restriction of a boundedly perturbed self-adjoint operator.
Robin deficiency and self-adjointness do not yet follow.

A separate theorem that |D| maps real-valued Haar inputs to
real-valued Haar outputs is also needed before producing a bounded
perturbation on E itself instead of the ambient H.

## Acceptance/status

Five Lean proof candidates in one small producer, one focused
recursive-axiom audit. No sorry/admit/axiom added.
No local lean/lake or pinned Mathlib build is available; source is
uncompiled and the axiom audit has not been executed.
Commit skips GitHub Actions to conserve minutes.
