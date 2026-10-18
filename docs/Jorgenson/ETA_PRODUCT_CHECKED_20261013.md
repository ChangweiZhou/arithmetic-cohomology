# Checked eta logarithmic product — 2026-10-13

The existing `ForwardDedekindEtaLogProduct` producer now passes Lean 4.28.0 with Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The sole proof repair is `UpperHalfPlane.coe_im` before the final arithmetic normalization; statements and imports are unchanged.

For every actual upper-half-plane point `z`, the checked results establish absolute summability of the eta logarithmic factors, their exponential product formula, and
`log ‖eta z‖ = -π Im(z)/12 + ∑ₙ log ‖1 - eta_q n z‖`.

`Verification/JorgensonDedekindEtaLogProductAudit.lean` ordinarily imports the producer and reports only `propext`, `Classical.choice`, and `Quot.sound` for all three endpoints. The final producer/audit pair passed at 02:38 UTC under 180 seconds/6500 MiB per source; no prerequisite project module was compiled. Detailed source/setup/artifact receipts and the earlier failed normalization attempt remain local.

This validates a leaf used by the square eta work and by `ForwardEllipticComplexLambertEta`. It does not validate those consumers, the spectral finite-part evaluation, the canonical genus-one constant, or a geometric degeneration/Quillen comparison. Incoming source work through inspected commit `ba22f590624a4299a2262e3157633e6734c1bdeb` is preserved without a new checked-status claim.

Exact accepted producer SHA256: `8776a7eb307f790de6818ea7319d6fcf7a624ed2d270b4bc6764aad997f531c4`.
Audit SHA256: `065f689c6b192d966061dc8f90fa269731c55c3237f911c2bae6995671ef2909`.
Local terminal receipt SHA256: `704349a6e15a83f4984b790c4126ecff6d3e762b5a17e037d6fa2704b7f281be`.
