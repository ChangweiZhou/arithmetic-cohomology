# Checked determinant normalization and reciprocal-integral bridge

## Status and historical source headers

The exact sources in this packet are checked. The reciprocal producer and
audit completed on 2026-10-17 at 00:12:06 and 00:12:16 UTC; root independently
accepted their evidence at 00:13:31 UTC. The final determinant-normalization
producer and audit completed at 00:24:14 and 00:24:25 UTC; root independently
accepted them at 00:25:49 UTC.

Both sources retain their earlier “UNCOMPILED SOURCE CANDIDATE” comments,
including the reciprocal source's pre-check “No build or kernel audit was
run.” Those comments describe their development state before the dated
executions. The successful terminals, accepted receipts and four audited
declarations supersede that historical status for the exact published hashes.
Checked bytes have not been silently edited. This clarification does not
accept or publish any other local candidate.

## 1. Determinant normalization is proved

`OrthonormalEvaluationDeterminantIntegral.lean` defines the actual determinant
of the finite evaluation matrix `f_i(P_j)`. On a sigma-finite measure space,
the mixed-integrability theorem assumes integrability of the one-point
products and the Kronecker Gram identities. It proves integrability of the
squared determinant and that its integral over the r-fold product measure is
`r!`. The L2 version derives mixed-product integrability from the genuine
`MemLp (f i) 2` inputs. It includes the empty-family case r=0.

The proof expands the determinant into signed permutation pairs, applies
finite-product Fubini and orthogonality, and counts the diagonal permutations.
The r-point determinant integral is a conclusion, not a premise. Global
Hermitian line-frame identification and specialization to actual H0 are
separate obligations.

## 2. Reciprocal integration and the correctly directed volume bound

`Section3ReciprocalIntegral.lean` is a generic analytic bridge. Its inputs
include a positive real V, an integrable real function D with integral r!,
a residual function v nonzero almost everywhere, and the almost-everywhere
denominator-cleared identity
`V * W = (pi^r / r!) * D * v`.
It derives integrability of `v^-1 * W`, its integral `pi^r / V`, and
`V^-1 = (pi^r)^-1 * integral(v^-1 * W)`. Exceptional loci are handled
almost everywhere; the proof does not divide by potentially vanishing W.

For a probability measure, positive c and B, `c <= v` and `W <= B`
almost everywhere, the second theorem proves
`c * pi^r / B <= V`. An upper bound for the Green product thus gives a
lower bound for V. The intended W is the ordered Green product; for symmetric
Green factors it is the square of the unordered product.

These declarations treat D, v, W and V as inputs. Their identification with
the original geometric determinant, residual volume, Green product and
canonical volume remains to be proved. The first module supplies a general
r! normalization, but this packet does not add a geometric specialization or
a new theorem joining the two modules in the original setting. No final
volume inequality is taken as an assumption.

## Checks and preserved repair history

Each producer and each focused audit passed its own-header setup and compiler
calls. All eight calls exited zero; the four compiler stderr files are empty.
Audit setup replays linter warnings about unused/unreachable `ring` tactics
or an unused section variable. The four public theorem audit reports use only
`propext`, `Classical.choice` and `Quot.sound`.

The reciprocal source passed its first gate after a header-only adaptation.
The normalization source had two failed gates, both retained with their exact
source/setup archives and terminal/log hashes. Repairs made the product
measure/integrand explicit, reordered a finite double sum, exposed the real
part in an integrability goal, and replaced `if_pos rfl` with `if_true`.
Public statements, hypotheses, imports and heartbeat limits stayed unchanged.
Only the final accepted source is published.

The packet rechecks both accepted source/audit pairs, 28 producer artifact
facets, configuration pins, exact setup/compiler logs, direct official facets,
and clean postchecks. Each producer imports only Mathlib; its own audit is its
only project-dependent source. No donor source, aggregate facade, compiled
artifact, failed candidate or unrelated source change is included. This is
focused qualification, not a full branch build.

## Remaining scope

The results cut two analytic substeps beneath T04/T05. They do not complete
actual-H0 unit-ball volume, canonical metric/measure, global Hermitian/frame
and determinant-volume identification, the original geometric pointwise
identity, or full arithmetic Riemann–Roch. Uncompiled H0, volume, Bergman and
ideal candidates remain excluded. The
[hostile-bisection memo](../FALTINGS_HOSTILE_BISECTION_GAPS_2026-10-16.md)
is unchanged, and the [active ledger](../FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md)
records the dated partial progress.

See the [compact dated receipt](../../verification/faltings-section3-determinant-integrals-20261017/CHECKED_RECEIPT.json),
[reciprocal audit output](../../verification/faltings-section3-determinant-integrals-20261017/Section3ReciprocalIntegralAudit.log)
and [determinant audit output](../../verification/faltings-section3-determinant-integrals-20261017/OrthonormalEvaluationDeterminantIntegralAudit.log).
