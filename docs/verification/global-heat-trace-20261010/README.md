# Original global heat trace expansion

This additive checkpoint constructs the two-term small-time trace expansion for the original spectral Laplacian of the smooth complex fibre, using the given finite frame partition, smooth area density and smooth line metric.

For all sufficiently small positive t, the original spectral heat trace differs from

    Area/(pi*t) - AreaLog/(24*pi) - LineLog/(8*pi)

by at most B*sqrt(t), for a constructed B >= 0. The leading and constant coefficients use the existing partition heat integrals. The final theorem constructs the needed kernel comparison, diagonal estimate, integrability, partition localization and common positive time interval; none is supplied as a premise. Taking real parts gives the accepted TwoTermExpansion adapter with exponent 1/2.

Endpoints:

- `exists_complexFibreIntegratedHeatTraceAsymptotic`
- `complexFibreIntegratedHeatTwoTermExpansion`

The 170 source additions are the exact checked dependency closure above the 73 published boundary modules. Existing source files and public APIs remain unchanged. In particular, the published supported form-pairing boundary is preserved. A focused endpoint import check prioritized those exact published artifacts and passed.

`index.json` records the pinned baseline, runtime, boundary hashes, scope and focused import check. `receipts-01.json` through `receipts-03.json` record every added source hash and its exact successful Lean receipt/log. Only accepted sources are included. This checkpoint does not assert the Quillen metric comparison, anomaly formula, integral Mumford isometry or full DRR.
