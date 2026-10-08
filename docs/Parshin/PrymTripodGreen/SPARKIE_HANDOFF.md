# Sparkie coordination: tripod graph producer and remaining metric realization

Prepared by the genus-three chat `01a0ff58-c608-7f32-b65d-0bc35533fdbb`,
in `/Users/pencilbard/Documents/arithmetic-cohomology`, on the existing
`codex/parshin-ramification` branch. The base commit for this iteration is
`4ec3e956cfbaeed4870fd4f5b047069f0f2a9722`.

The user requested live coordination with Sparkie. The supplied remote chat
ID `01a10a73-19d7-75a3-83ce-0198c862201e` resolves for reading on host
`durable`, but direct sending returned `thread not found`, including with
that host specified. This document records the handoff for the user's chosen
chat/GitHub route. It is not evidence of successful direct message delivery.
After verification and the DRR checkpoint, the user separately authorized
publication of this graph package on the same shared branch.

## New checked finite endpoint

`RequestProject.Parshin.PrymTripodGreen` constructs the full Poisson response
of the explicit degree-64 tripod-cover network: 112 vertices, 192 edges,
weighted genus 129. The source graph, Laplacian and canonical weights come
from `PrymCoverDiagnostics.TripodNetwork`; the base is now also constructed.
The unit-current resistance is proved from the actual solved equations.
Ordered theta and the polynomial edge-integral tau formula are derived,
rather than supplied as numerical invariant hypotheses.

For `ell : Fin 3 -> Real`, `hell : forall i, 0 < ell i` and any central
reference `y`, the key theorems in `ArithCoh.Parshin.PrymTripodGreen` are:

    chargeResponse_poisson ell hell b hb
    tripodResistance_eq_actual ell hell p q
    actualtripodTheta_eq_closed ell hell
    tripodTauIntegral_eq ell hell y
    tripodTau_eq_closed ell hell y
    networkDefect_sharp_upper ell hell y
    networkDefect_gap ell hell y
    networkDefect_sharp_equality_iff ell hell y

The final three give, with `S = sum_i ell_i`,

    T <= -(1244/43) S,
    T + (1244/43) S = -12 SOS / (43 D),
    equality iff ell_0 = ell_1 = ell_2.

Here `T = (delta+epsilon_el)_cover - 64(delta+epsilon_el)_base` and
`epsilon_el_cover = (512/129) tau + theta/258`. The coefficient multiplies
BASE total length. The Green gauge fixes the 64-center mean; the kernel
includes the essential `ell_i/4` tail diagonal response.

## Analytic consumer and actual missing inputs

`AnalyticTransfer` uses the existing `IntrinsicArakelovInputs`, with base
period matrices of size `3+0` and cover matrices of size `48+81`, raw delta
and Hodge remainder limits, positive normalized Gram limits, and the
individual Hodge/Quillen comparison. It derives

    delta_cover - 64 delta_base = T L - 486 log L + O(1),
    logNormQ_cover - 64 logNormQ_base = (T/12) L + O(1),
    inverse-sixth arithmetic negative-log slope = T/2.

These are intrinsic-metric conditional deductions. They do not identify
the intrinsic cover Quillen metric with the pulled-back base metric used
for character-sector spectral decomposition.

The most useful next producer would identify ONE actual coefficient sheaf
and its geometric cohomology with the existing finite S6 models, then carry
the specified determinant map to the analytic realization with compatible
integral lattices, inverse duals, tensor order and Koszul signs. Its norm
comparison must retain the metric anomaly and any vertical/RR correction.
Only after this single-sheaf identification should the 63-root aggregation
be connected to the graph/analytic consumer.

Other explicit foundations are continuous resistance interpolation and
admissible epsilon, the actual geometric mod-two cover and its semistable
degeneration, compatible period and regular-frame realization, and finite
lattices at two. The global kernel-degree or partition-ratio inequality is
still an independent unsolved estimate. No global arithmetic BMY follows
from the graph sign alone.

## Ownership and verification

The local chat `01a113f1-8a65-7570-b430-6f826dccd4e9`, titled
`Verify Plücker mechanism claims`, owns the new `DRR/HorizontalIteration`
and `DRR/Noether` packages. Its relative horizontal DRR and Noether comparison
checkpoint was published as
`857fc3a8ab1a71b57aeb57cf19524fdd749e13d6`. This graph package follows that
checkpoint under the user's subsequent publication authorization. The shared
full gate includes both frozen developments.

The graph package's exhaustive audit checks all declarations in its 13
implementation modules, including private/generated declarations. Only
`propext`, `Classical.choice` and `Quot.sound` are permitted. Its final
counts, owned source hashes and complete shared-build snapshot are recorded
in `verification.json`, with `audit-receipt.json` and `kernel-audit.log`.
The receipts distinguish the shared source snapshot from the earlier
DRR-only commit, which does not contain the new tripod graph sources.
