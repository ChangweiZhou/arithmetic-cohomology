# Checked positive fixed-ideal tensor transports

The exact original positive source/target and principal-span coordinate definitions were isolated from the broad curve imports. That core, the new full transport proofs, and their ordinary four-endpoint audit passed local Lean checks on 2026-10-13. The reports use only `propext`, `Classical.choice`, and `Quot.sound`.

The proved source and target composites factor as the tensor of the actual fixed-ideal component maps, with the second map inverse-dualized. The genuine reference-generator transitions then give both full linear-equivalence naturality squares. No equality of transport maps is assumed, and no quadratic scalar law is needed for these separate squares.

Checked modules are `FiniteNormPrincipalCoordinatesCore`, `PositiveFixedIdealTransport`, and `PositiveFixedIdealTransportAudit`. The two original compatibility facades preserve every old public import and all unmoved declarations, but their broad closures remain uncompiled.

The source-level application to the original curve's Q2/Q1 and P/B ideals is prepared separately and uncompiled. Its original H0 comparison, reference generators and individual geometric scalar identities still need validation. Global integral norm descent, the canonical Mumford section with its divisor orders, and full metric DRR remain open. Detailed metadata remains local.
