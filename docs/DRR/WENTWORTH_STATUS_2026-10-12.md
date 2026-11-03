# Wentworth: current proof and verification map

Reconciled 2026-10-12 against canonical branch `codex/wentworth-branch`,
head `9b7070a74c48fc65134dc27214cd305cb4cca786`.
This is a navigation and verification index, not a new theorem claim.

## Start here

- [Paper theorem dependencies](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md):
  original W08, W12 and Addendum statements, normalization warnings, and
  all major endpoints. Its implementation-gate section records the earlier
  frontier; use the verification distinctions below for current work.
- [Checked actual smooth exterior realization](WENTWORTH_ACTUAL_EXTERIOR_SMOOTH_REALIZATION_2026-10-11.md):
  the last source-matched checkpoint reconciled in this recovery.
- [Unified forward/reverse source development](WENTWORTH_UNIFIED_TWO_FRONT_SWEEP_2026-10-11.md):
  the two preserved proof histories and their common jump-ratio interface.
- [Latest signed-Haar and Fay analytic candidates](WENTWORTH_SIGNED_HAAR_FAY_WEIERSTRASS_2026-10-11.md):
  recent source statements, assumptions and outstanding geometric attachments.

## Reconciled checked checkpoint

Commit `eaad3660c74fe8baa4c48d6660c8e48974824912` is an ancestor of the
current head. Its [published receipt](../../verification/wentworth-actual-exterior-smooth-realization-20261011/receipt.json)
records ten successful source-matched checks and fifteen recursive axiom
reports using only `propext`, `Classical.choice` and `Quot.sound`.
All 276 source blobs in that receipt still match the current branch,
and all ten recorded check logs remain present. This comparison did not
rerun Lean and is not a whole-branch build.

The checkpoint constructs, from each original smooth scalar datum, the
actual disk-constrained energy minimizer and an original globally smooth
cutoff realization. On every strictly larger closed coordinate exterior,
its real projection lies in the actual real harmonic exterior space.
The exact scalar-area L² multiplier identity and the minimizer's original
energy bound are retained. The checkpoint does not assert a boundary
trace identity at the smaller constrained radius.

The source union has 266 unchanged dependencies and ten new checkpoint
sources. Verification details and the exact source hashes belong to the
receipt, rather than to a second copied manifest in this index.

## Later source candidates: preserve, then certify

The branch also contains later proof development. The linked development
notes explicitly label their new modules as uncompiled source candidates.
Their audit files are requested checks, not observed passing reports.
This index does not classify every later commit or invalidate earlier
checked prerequisites.

### Forward boundary and determinant route

The source chain develops completed real traces, actual exterior trace
range density, geometric real DtN relations, closed-graph constructions,
and bounded Fourier-defect comparisons. The
[radial and trace-development record](WENTWORTH_RADIAL_TRACE_DENSITY_REDUCTION_2026-10-11.md)
tracks those intermediate candidates and their verification boundary.

The later [two-front summary](WENTWORTH_UNIFIED_TWO_FRONT_SWEEP_2026-10-11.md)
separately identifies the unresolved geometric H¹ graph-core issue:
real L² density alone does not show that original exterior-harmonic traces
form a core for the maximal Fourier derivative domain. Genuine mode lifts
or approximants with joint value and normal convergence are still required
by that route.

The [signed-Haar candidates](WENTWORTH_SIGNED_HAAR_FAY_WEIERSTRASS_2026-10-11.md)
use the full two-sign complex circle and give a summable rank-one-series
bound after an arbitrary bounded complex-linear right factor. They do not
yet identify that factor with the actual geometric continuation inverse,
identify the original jump remainder, or construct a library trace-class
operator and its regularized determinant. Operator-norm convergence alone
is insufficient for the determinant limit.

### Reverse metric-degeneration route

The same latest note develops uniform Fay-series convergence and parameter
holomorphy from explicit coefficient bounds. The missing geometric input
is the original A-period-normalized plumbing differential family and its
common Cauchy bounds, with the limiting differential germ identified.
The actual Arakelov measure and remaining anomaly terms must then be
attached. These are not consequences of a generic summability estimate.

## Major endpoints remain explicit

The main W08 chain is

**actual exterior boundary problem → Proposition 3.5 → Corollary 3.6
(the limit 1/2) → Proposition 5.1 → Theorem 1.3.**

The BFK/anomaly and plumbing/prime-form branches in the
[paper roadmap](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md) remain
indispensable. The numerical half-limit model and the conditional
forward/reverse bridge do not discharge the actual spectral determinant
or Arakelov degeneration hypotheses. W12 and Addendum insertion/Deligne
endpoints remain separately tracked there.

Real trace density precedes complexification. The bounded continuation
object is the inverse-direction outer restriction `E^-1`, not an
unrestricted inward continuation operator `E`.

## Bounded validation and maintenance plan

1. Preserve all existing Lean sources, verification receipts and both
   merged histories. The canonical write branch remains
   `codex/wentworth-branch`.
2. Restore the pinned Lean 4.28.0 / Mathlib
   `8f9d9cff6bd728b17a24e163c9402775d9e6a365` environment before treating
   a source candidate as checked. Recover exact source bytes and artifacts;
   a remembered hash or an audit declaration is not a passing build.
3. Select the first indispensable unverified producer on the actual
   geometric dependency chain. Check only the required source slice and
   its recursive axiom reports, recording source hashes and real results.
4. Keep compilation, mathematical completion and publication distinct.
   Use the established exclusive, bounded local compiler lane and do not
   request hosted CI or a whole-repository rebuild as part of this cleanup.

This cleanup changes documentation navigation only; no theorem source,
import graph, receipt or branch history is changed.
