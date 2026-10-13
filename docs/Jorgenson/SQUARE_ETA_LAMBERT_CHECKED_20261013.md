# Actual eta(i) normalization from the Lambert series

The genuine logarithmic interchange is now checked:
`kroneckerLambert_eq_negativeLogProduct`, for `0 < q < 1`, identifies
`∑' k, q^(k+1) / ((k+1)*(1-q^(k+1)))` with `∑' m, -log(1-q^(m+1))`.
The proof supplies absolute double-series summability, the actual logarithm power series, and the geometric column sum.

`squareEta_log_norm_eq_lambert` then proves, for the original Mathlib Dedekind eta and `q = exp(-2π)`,
`log ‖eta(i)‖ = -π/12 - ∑' k, q^(k+1) / ((k+1)*(1-q^(k+1)))`.
The exact q-product and its `π/12` factor are derived; no eta normalization or Kronecker finite part is assumed.

Both producers and the ordinary joint audit passed under the fixed 180-second/6500-MiB limits. All six audit reports use only `propext`, `Classical.choice`, and `Quot.sound`. The unchanged eta log-product prerequisite was genuinely rebuilt after the workspace reset. Historical draft comments in the sources are superseded by this exact-byte check: Lambert SHA256 `c9ce3736acfc296493f004c6d932aefbdcd6d7069280422bd83ee1dda26b5f7f`; eta bridge SHA256 `a2dd866c2a86b067293ab0c171c84cf04c21e7a917be54ca06deb24ddf844f6d`. Detailed setups, artifact hashes and terminal records remain local; this is not a broad branch build.

## Next genuine interface

This is the eta normalization used by the source-written `actualSquareKroneckerRemainder_one_eq_eta`. Its remaining input is the original real reciprocal-quadratic row and its literal continuum integral, followed by the Epstein pole-subtracted limit and spectral/Mellin identification. These checks do not yet establish the full scalar determinant, intrinsic spin-form metric, `a(1)=0`, geometric degeneration, or the canonical Quillen/DRR map isometry.
