# Literal Haar determinant coefficient majorant

Checked on 2026-10-13 with Lean 4.28.0 and Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The producer and ordinary three-report axiom audit passed under 180 seconds/source, 6500 MiB virtual memory and one thread. Reports use only `propext`, `Classical.choice`, and `Quot.sound`. The preparation-status comment in the exact source predates this acceptance.

`WentworthHaarPairingDeterminantMajorant` proves, on the original complex probability-Haar boundary Hilbert space H:

- `haar_pairing_det_norm_le_factorial_mass`: the determinant of the literal matrix ⟨vᵢ,uⱼ⟩ has norm at most n! times ∏ᵢ‖vᵢ‖‖uᵢ‖.
- `haar_normalized_pairing_det_norm_le_mass`: dividing that determinant by n! leaves the product-mass bound.
- `sewn_haar_normalized_pairing_det_norm_le_mass`: the same bound for the actual plumbing transform (S u,S†v), using the checked original-map pairing identity.

This matches the original annulus and geometric-continuation rank-one presentations by absorbing each signed scalar weight into the range vector u. No finite-dimensional assumption is made on H. The one local repair supplies the explicit function in the finite permutation-product rewrite; statements and imports are unchanged.

The source SHA256 is `7f0cbf983692242b622f44568f4bea31d34040f1f5ef476aeb382810141b57c0`; audit SHA256 is `63cf571167b48a04a33bec9097f9fc615201e35345cee42eb6c4406a30b60977`. Captured producer/audit receipt SHA256 is `8e77356f3266d9f3b73991d7cceab4e10792d16332e8225553ca23b8128b91eb`.

The tuple-sum and degree-series convergence candidates remain uncompiled. Presentation independence, finite-section comparison, attachment to the complete original geometric two-cap correction, and its global jump/primed-zeta determinant comparison are separate obligations. This finite bound does not supply the physical jump ratio or the paper normalization constant. Broad compatibility facades retain their previously recorded uncompiled status.
